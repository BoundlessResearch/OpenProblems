import Boundless.Problems.Curated.CS_F_LOG_0015

/-!
Disproof of CS-F-LOG-0015 (The Madlener-Otto Conjecture).

We exhibit an explicit 3-letter, 23-rule finite, confluent, strictly length-reducing
string-rewriting system over `{0, 1, 2}` presenting the non-plain virtually free group
`D_3 *_{C_2} D_3 = <r, s, t | r^3 = s^2 = t^3 = 1, srs = r^2, sts = t^2>` via the
non-inverse-closed monoid generating set `0 = r`, `1 = rt`, `2 = s r^2 t`.
-/

namespace MadlenerOttoCounterexample

open Boundless.Curated.CS_F_LOG_0015

/-! Part 1: The 3-letter, 23-rule length-reducing SRS -/

abbrev Letter := Fin 3
abbrev Word := List Letter

def la : Letter := ⟨0, by decide⟩
def lb : Letter := ⟨1, by decide⟩
def lc : Letter := ⟨2, by decide⟩

def rules23 : List (Word × Word) :=
  [ ([la, la, la], [])
  , ([lc, la, la, lc], [la])
  , ([lb, la, la, lb, lb], [lc, la, lc])
  , ([lb, la, la, lb, lc], [lc, la, lb])
  , ([lb, la, la, lc, lb], [la, la, lc])
  , ([lb, la, la, lc, lc], [la, la, lb])
  , ([lc, la, la, lb, lb], [lb, la, lc])
  , ([lc, la, la, lb, lc], [lb, la, lb])
  , ([la, la, lb, la, la, lc], [lb, la, la, lc, la])
  , ([la, lb, la, la, lc, la], [lb, la, la, lc])
  , ([lb, la, la, lb, la, la], [lc, lb, la, la, lc])
  , ([lb, la, la, lb, la, lb], [lc, lc])
  , ([lb, la, la, lb, la, lc], [lc, lb])
  , ([lb, la, la, lc, la, la], [la, lb, la, la, lc])
  , ([lb, la, la, lc, la, lb], [la, lc])
  , ([lb, la, la, lc, la, lc], [la, lb])
  , ([lb, la, lb, la, la, lc], [lc, la, la, lb, la])
  , ([lb, lb, la, la, lc, la], [lc, la, la, lb])
  , ([lc, la, la, lb, la, la], [lb, lb, la, la, lc])
  , ([lc, la, la, lb, la, lb], [lb, lc])
  , ([lc, la, la, lb, la, lc], [lb, lb])
  , ([lc, la, lb, la, la, lc], [lb, la, la, lb, la])
  , ([lc, lb, la, la, lc, la], [lb, la, la, lb])
  ]

def counterSRS : FiniteSRS :=
  { alphabetSize := 3, rules := rules23 }

theorem rules23_lr_ok : rules23.all (fun p => decide (p.2.length < p.1.length)) = true := by decide

theorem counterSRS_isLengthReducing : isLengthReducing counterSRS := by
  intro rule hmem
  have h := List.all_eq_true.mp rules23_lr_ok rule hmem
  exact of_decide_eq_true h

/-! Part 2: General rewriting lemmas and Newman's Lemma -/

theorem rewriteStar_single {S : FiniteSRS} {u v : List (Fin S.alphabetSize)}
    (h : RewriteStep S u v) : RewriteStar S u v :=
  RewriteStar.tail (RewriteStar.refl u) h

theorem rewriteStar_trans {S : FiniteSRS} {u v w : List (Fin S.alphabetSize)}
    (h1 : RewriteStar S u v) (h2 : RewriteStar S v w) : RewriteStar S u w := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact RewriteStar.tail ih hstep

theorem rewriteStar_head {S : FiniteSRS} {u v w : List (Fin S.alphabetSize)}
    (h1 : RewriteStep S u v) (h2 : RewriteStar S v w) : RewriteStar S u w :=
  rewriteStar_trans (rewriteStar_single h1) h2

theorem rewriteStar_cases_head {S : FiniteSRS} {u v : List (Fin S.alphabetSize)}
    (h : RewriteStar S u v) : u = v ∨ ∃ u', RewriteStep S u u' ∧ RewriteStar S u' v := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    rcases ih with rfl | ⟨u', h1, h2⟩
    · exact Or.inr ⟨_, hstep, RewriteStar.refl _⟩
    · exact Or.inr ⟨u', h1, RewriteStar.tail h2 hstep⟩

theorem rewriteStep_ctx {S : FiniteSRS} (p s : List (Fin S.alphabetSize))
    {u v : List (Fin S.alphabetSize)} (h : RewriteStep S u v) :
    RewriteStep S (p ++ u ++ s) (p ++ v ++ s) := by
  rcases h with ⟨p0, s0, l, r, hr, hu, hv⟩
  refine ⟨p ++ p0, s0 ++ s, l, r, hr, ?_, ?_⟩
  · subst hu
    simp [List.append_assoc]
  · subst hv
    simp [List.append_assoc]

theorem rewriteStar_ctx {S : FiniteSRS} (p s : List (Fin S.alphabetSize))
    {u v : List (Fin S.alphabetSize)} (h : RewriteStar S u v) :
    RewriteStar S (p ++ u ++ s) (p ++ v ++ s) := by
  induction h with
  | refl => exact RewriteStar.refl _
  | tail _ hstep ih => exact RewriteStar.tail ih (rewriteStep_ctx p s hstep)

theorem rewriteStep_length_lt {S : FiniteSRS} (hlr : isLengthReducing S)
    {u v : List (Fin S.alphabetSize)} (h : RewriteStep S u v) : v.length < u.length := by
  rcases h with ⟨p, s, l, r, hr, hu, hv⟩
  have hlt : r.length < l.length := hlr (l, r) hr
  rw [hu, hv]
  simp only [List.length_append]
  omega

def isLocallyConfluent (S : FiniteSRS) : Prop :=
  ∀ u v1 v2 : List (Fin S.alphabetSize),
    RewriteStep S u v1 → RewriteStep S u v2 →
    ∃ w : List (Fin S.alphabetSize), RewriteStar S v1 w ∧ RewriteStar S v2 w

theorem newman_aux {S : FiniteSRS} (hlr : isLengthReducing S) (hlc : isLocallyConfluent S) :
    ∀ n : Nat, ∀ u v1 v2 : List (Fin S.alphabetSize),
      u.length ≤ n →
      RewriteStar S u v1 → RewriteStar S u v2 →
      ∃ w : List (Fin S.alphabetSize), RewriteStar S v1 w ∧ RewriteStar S v2 w := by
  intro n
  induction n with
  | zero =>
    intro u v1 v2 hlen h1 h2
    rcases rewriteStar_cases_head h1 with rfl | ⟨u1, hs1, _⟩
    · exact ⟨v2, h2, RewriteStar.refl v2⟩
    · have := rewriteStep_length_lt hlr hs1
      omega
  | succ n ih =>
    intro u v1 v2 hlen h1 h2
    rcases rewriteStar_cases_head h1 with rfl | ⟨u1, hs1, h1'⟩
    · exact ⟨v2, h2, RewriteStar.refl v2⟩
    · rcases rewriteStar_cases_head h2 with rfl | ⟨u2, hs2, h2'⟩
      · exact ⟨v1, RewriteStar.refl v1, rewriteStar_head hs1 h1'⟩
      · have hlen1 : u1.length ≤ n := by
          have := rewriteStep_length_lt hlr hs1
          omega
        have hlen2 : u2.length ≤ n := by
          have := rewriteStep_length_lt hlr hs2
          omega
        obtain ⟨u3, h13, h23⟩ := hlc u u1 u2 hs1 hs2
        obtain ⟨w1, hv1w1, hu3w1⟩ := ih u1 v1 u3 hlen1 h1' h13
        have hu2w1 : RewriteStar S u2 w1 := rewriteStar_trans h23 hu3w1
        obtain ⟨w, hw1w, hv2w⟩ := ih u2 w1 v2 hlen2 hu2w1 h2'
        exact ⟨w, rewriteStar_trans hv1w1 hw1w, hv2w⟩

theorem newman {S : FiniteSRS} (hlr : isLengthReducing S) (hlc : isLocallyConfluent S) :
    isConfluent S :=
  fun u v1 v2 h1 h2 => newman_aux hlr hlc u.length u v1 v2 (Nat.le_refl _) h1 h2

theorem thueCong_of_rewriteStar {S : FiniteSRS} {u v : List (Fin S.alphabetSize)}
    (h : RewriteStar S u v) : ThueCong S u v := by
  induction h with
  | refl => exact ThueCong.refl _
  | tail _ hstep ih => exact ThueCong.trans ih (ThueCong.step hstep)

theorem thueCong_ctx {S : FiniteSRS} (p s : List (Fin S.alphabetSize))
    {u v : List (Fin S.alphabetSize)} (h : ThueCong S u v) :
    ThueCong S (p ++ u ++ s) (p ++ v ++ s) := by
  induction h with
  | refl => exact ThueCong.refl _
  | step hstep => exact ThueCong.step (rewriteStep_ctx p s hstep)
  | symm _ ih => exact ThueCong.symm ih
  | trans _ _ ih1 ih2 => exact ThueCong.trans ih1 ih2

theorem thueCong_append {S : FiniteSRS} {u1 v1 u2 v2 : List (Fin S.alphabetSize)}
    (h1 : ThueCong S u1 v1) (h2 : ThueCong S u2 v2) :
    ThueCong S (u1 ++ u2) (v1 ++ v2) := by
  have ha : ThueCong S (u1 ++ u2) (v1 ++ u2) := by
    have := thueCong_ctx [] u2 h1
    simpa using this
  have hb : ThueCong S (v1 ++ u2) (v1 ++ v2) := by
    have := thueCong_ctx v1 [] h2
    simpa using this
  exact ThueCong.trans ha hb

theorem church_rosser {S : FiniteSRS} (hconf : isConfluent S)
    {u v : List (Fin S.alphabetSize)} (h : ThueCong S u v) :
    ∃ w : List (Fin S.alphabetSize), RewriteStar S u w ∧ RewriteStar S v w := by
  induction h with
  | refl u => exact ⟨u, RewriteStar.refl u, RewriteStar.refl u⟩
  | step hstep => exact ⟨_, rewriteStar_single hstep, RewriteStar.refl _⟩
  | symm _ ih =>
    obtain ⟨w, h1, h2⟩ := ih
    exact ⟨w, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨w1, huw1, hvw1⟩ := ih1
    obtain ⟨w2, hvw2, hww2⟩ := ih2
    obtain ⟨w, hw1w, hw2w⟩ := hconf _ w1 w2 hvw1 hvw2
    exact ⟨w, rewriteStar_trans huw1 hw1w, rewriteStar_trans hww2 hw2w⟩

def isIrreducible (S : FiniteSRS) (u : List (Fin S.alphabetSize)) : Prop :=
  ∀ v : List (Fin S.alphabetSize), ¬ RewriteStep S u v

theorem rewriteStar_eq_of_irred {S : FiniteSRS} {u v : List (Fin S.alphabetSize)}
    (hirr : isIrreducible S u) (h : RewriteStar S u v) : u = v := by
  rcases rewriteStar_cases_head h with rfl | ⟨u', hstep, _⟩
  · rfl
  · exact False.elim (hirr u' hstep)

theorem thueCong_eq_of_irred {S : FiniteSRS} (hconf : isConfluent S)
    {u v : List (Fin S.alphabetSize)} (hu : isIrreducible S u) (hv : isIrreducible S v)
    (h : ThueCong S u v) : u = v := by
  obtain ⟨w, huw, hvw⟩ := church_rosser hconf h
  have h1 := rewriteStar_eq_of_irred hu huw
  have h2 := rewriteStar_eq_of_irred hv hvw
  exact h1.trans h2.symm

/-! Part 3: Verified fuel-bounded reducer and Critical Pair Confluence -/

def matchPrefix : Word → Word → Option Word
  | [], w => some w
  | _ :: _, [] => none
  | x :: xs, y :: ys => if x == y then matchPrefix xs ys else none

theorem matchPrefix_sound : ∀ l w rest : Word, matchPrefix l w = some rest → w = l ++ rest := by
  intro l
  induction l with
  | nil =>
    intro w rest h
    simp only [matchPrefix, Option.some.injEq] at h
    exact h
  | cons x xs ih =>
    intro w rest h
    cases w with
    | nil => simp [matchPrefix] at h
    | cons y ys =>
      simp only [matchPrefix] at h
      split at h
      · rename_i heq
        have hxy : x = y := by simpa using heq
        have hrest := ih ys rest h
        subst hxy
        simp [hrest]
      · simp at h

def applyRuleAt (l r : Word) : Word → Option Word
  | [] =>
    match matchPrefix l [] with
    | some suf => some (r ++ suf)
    | none => none
  | x :: xs =>
    match matchPrefix l (x :: xs) with
    | some suf => some (r ++ suf)
    | none =>
      match applyRuleAt l r xs with
      | some ys => some (x :: ys)
      | none => none

theorem applyRuleAt_sound (l r : Word) (hmem : (l, r) ∈ counterSRS.rules) :
    ∀ w w' : Word, applyRuleAt l r w = some w' → RewriteStep counterSRS w w' := by
  intro w
  induction w with
  | nil =>
    intro w' h
    simp only [applyRuleAt] at h
    cases hm : matchPrefix l [] with
    | some suf =>
      rw [hm] at h
      simp only [Option.some.injEq] at h
      have hpre := matchPrefix_sound l [] suf hm
      refine ⟨([] : Word), suf, l, r, hmem, ?_, ?_⟩
      · exact hpre
      · exact h.symm
    | none =>
      rw [hm] at h
      simp at h
  | cons x xs ih =>
    intro w' h
    simp only [applyRuleAt] at h
    cases hm : matchPrefix l (x :: xs) with
    | some suf =>
      rw [hm] at h
      simp only [Option.some.injEq] at h
      have hpre := matchPrefix_sound l (x :: xs) suf hm
      refine ⟨([] : Word), suf, l, r, hmem, ?_, ?_⟩
      · exact hpre
      · exact h.symm
    | none =>
      rw [hm] at h
      cases hr : applyRuleAt l r xs with
      | none =>
        rw [hr] at h
        simp at h
      | some ys =>
        rw [hr] at h
        simp only [Option.some.injEq] at h
        subst h
        have hstep := ih ys hr
        have hctx : RewriteStep counterSRS (([x] : Word) ++ xs ++ ([] : Word))
            (([x] : Word) ++ ys ++ ([] : Word)) :=
          rewriteStep_ctx (S := counterSRS) ([x] : Word) ([] : Word) hstep
        simpa using hctx

def reduceOnceRules : List (Word × Word) → Word → Option Word
  | [], _ => none
  | (l, r) :: rest, w =>
    match applyRuleAt l r w with
    | some w' => some w'
    | none => reduceOnceRules rest w

theorem reduceOnceRules_sound :
    ∀ rs : List (Word × Word),
      (∀ rule ∈ rs, rule ∈ counterSRS.rules) →
      ∀ w w' : Word, reduceOnceRules rs w = some w' → RewriteStep counterSRS w w' := by
  intro rs
  induction rs with
  | nil =>
    intro _ w w' h
    simp [reduceOnceRules] at h
  | cons hd tl ih =>
    intro hsub w w' h
    rcases hd with ⟨l, r⟩
    simp only [reduceOnceRules] at h
    cases ha : applyRuleAt l r w with
    | some y =>
      rw [ha] at h
      simp only [Option.some.injEq] at h
      subst h
      exact applyRuleAt_sound l r (hsub (l, r) (List.mem_cons_self ..)) w y ha
    | none =>
      rw [ha] at h
      exact ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) w w' h

def reduceOnce (w : Word) : Option Word := reduceOnceRules rules23 w

theorem reduceOnce_sound {w w' : Word} (h : reduceOnce w = some w') :
    RewriteStep counterSRS w w' :=
  reduceOnceRules_sound rules23 (fun _ hx => hx) w w' h

def reduceFuel : Nat → Word → Word
  | 0, w => w
  | k + 1, w =>
    match reduceOnce w with
    | some w' => reduceFuel k w'
    | none => w

theorem reduceFuel_sound : ∀ k : Nat, ∀ w : Word, RewriteStar counterSRS w (reduceFuel k w) := by
  intro k
  induction k with
  | zero =>
    intro w
    exact RewriteStar.refl (S := counterSRS) w
  | succ k ih =>
    intro w
    simp only [reduceFuel]
    cases h : reduceOnce w with
    | none => exact RewriteStar.refl (S := counterSRS) w
    | some w' => exact rewriteStar_head (reduceOnce_sound h) (ih w')

theorem join_of_reduceFuel {k : Nat} {v1 v2 : Word}
    (h : reduceFuel k v1 = reduceFuel k v2) :
    ∃ w : Word, RewriteStar counterSRS v1 w ∧ RewriteStar counterSRS v2 w :=
  ⟨reduceFuel k v1, reduceFuel_sound k v1, h ▸ reduceFuel_sound k v2⟩

def checkPairAt (r1 r2 : Word × Word) (d : Nat) : Bool :=
  let l1 := r1.1
  let rhs1 := r1.2
  let l2 := r2.1
  let rhs2 := r2.2
  let suf := l1.drop d
  if suf.length ≤ l2.length then
    if suf == l2.take suf.length then
      reduceFuel 8 (rhs1 ++ l2.drop suf.length) == reduceFuel 8 (l1.take d ++ rhs2)
    else
      true
  else
    if suf.take l2.length == l2 then
      reduceFuel 8 rhs1 == reduceFuel 8 (l1.take d ++ rhs2 ++ suf.drop l2.length)
    else
      true

def checkAllPairsAt (r1 r2 : Word × Word) : Bool :=
  (List.range r1.1.length).all (fun d => checkPairAt r1 r2 d)

def checkAllCriticalPairs : Bool :=
  rules23.all (fun r1 => rules23.all (fun r2 => checkAllPairsAt r1 r2))

theorem allCriticalPairs_ok : checkAllCriticalPairs = true := by decide

theorem checkPairAt_holds {r1 r2 : Word × Word} {d : Nat}
    (hr1 : r1 ∈ rules23) (hr2 : r2 ∈ rules23) (hd : d < r1.1.length) :
    checkPairAt r1 r2 d = true := by
  have h1 := List.all_eq_true.mp allCriticalPairs_ok r1 hr1
  have h2 := List.all_eq_true.mp h1 r2 hr2
  exact List.all_eq_true.mp h2 d (List.mem_range.mpr hd)

theorem list_split_of_append_eq {α : Type} {a b c d : List α}
    (h : a ++ b = c ++ d) (hle : a.length ≤ c.length) :
    c = a ++ (c.drop a.length) ∧ b = (c.drop a.length) ++ d := by
  have htake : (a ++ b).take a.length = (c ++ d).take a.length := congrArg (List.take a.length) h
  rw [List.take_left, List.take_append_of_le_length hle] at htake
  have hdrop : (a ++ b).drop a.length = (c ++ d).drop a.length := congrArg (List.drop a.length) h
  rw [List.drop_left, List.drop_append_of_le_length hle] at hdrop
  constructor
  · conv => lhs; rw [← List.take_append_drop a.length c]
    rw [← htake]
  · exact hdrop

theorem ordered_local_confluence {u v1 v2 p1 s1 l1 r1 p2 s2 l2 r2 : Word}
    (hr1 : (l1, r1) ∈ counterSRS.rules) (hr2 : (l2, r2) ∈ counterSRS.rules)
    (hu1 : u = p1 ++ l1 ++ s1) (hv1 : v1 = p1 ++ r1 ++ s1)
    (hu2 : u = p2 ++ l2 ++ s2) (hv2 : v2 = p2 ++ r2 ++ s2)
    (hle : p1.length ≤ p2.length) :
    ∃ w : Word, RewriteStar counterSRS v1 w ∧ RewriteStar counterSRS v2 w := by
  have heq : p1 ++ (l1 ++ s1) = p2 ++ (l2 ++ s2) := by
    have := hu1.symm.trans hu2
    simpa [List.append_assoc] using this
  obtain ⟨hp2, hls⟩ := list_split_of_append_eq heq hle
  let mid := p2.drop p1.length
  have hp2' : p2 = p1 ++ mid := hp2
  have hls' : l1 ++ s1 = mid ++ (l2 ++ s2) := hls
  by_cases hdisj : l1.length ≤ mid.length
  · obtain ⟨hmid, hs1⟩ := list_split_of_append_eq hls' hdisj
    let gap := mid.drop l1.length
    have hmid' : mid = l1 ++ gap := hmid
    have hs1' : s1 = gap ++ (l2 ++ s2) := hs1
    refine ⟨p1 ++ r1 ++ gap ++ r2 ++ s2, ?_, ?_⟩
    · have hst : RewriteStep counterSRS v1 (p1 ++ r1 ++ gap ++ r2 ++ s2) := by
        refine ⟨(p1 ++ r1 ++ gap : Word), (s2 : Word), l2, r2, hr2, ?_, ?_⟩
        · change v1 = (p1 ++ r1 ++ gap) ++ l2 ++ s2
          rw [hv1, hs1']
          simp [List.append_assoc]
        · change p1 ++ r1 ++ gap ++ r2 ++ s2 = (p1 ++ r1 ++ gap) ++ r2 ++ s2
          rfl
      exact rewriteStar_single hst
    · have hst : RewriteStep counterSRS v2 (p1 ++ r1 ++ gap ++ r2 ++ s2) := by
        refine ⟨(p1 : Word), (gap ++ r2 ++ s2 : Word), l1, r1, hr1, ?_, ?_⟩
        · change v2 = p1 ++ l1 ++ (gap ++ r2 ++ s2)
          rw [hv2, hp2', hmid']
          simp [List.append_assoc]
        · change p1 ++ r1 ++ gap ++ r2 ++ s2 = p1 ++ r1 ++ (gap ++ r2 ++ s2)
          simp [List.append_assoc]
      exact rewriteStar_single hst
  · have hd_lt : mid.length < l1.length := Nat.lt_of_not_le hdisj
    have hcheck := checkPairAt_holds (r1 := (l1, r1)) (r2 := (l2, r2)) hr1 hr2 hd_lt
    have hmid_le : mid.length ≤ l1.length := Nat.le_of_lt hd_lt
    obtain ⟨hl1, hsuf⟩ := list_split_of_append_eq hls'.symm hmid_le
    let suf := l1.drop mid.length
    have hl1' : l1 = mid ++ suf := hl1
    have hsuf' : l2 ++ s2 = suf ++ s1 := hsuf
    have htake_l1 : l1.take mid.length = mid := by
      have := congrArg (List.take mid.length) hl1'
      rw [List.take_left] at this
      exact this
    by_cases hov : suf.length ≤ l2.length
    · obtain ⟨hl2, hs1⟩ := list_split_of_append_eq hsuf'.symm hov
      have htake_l2 : l2.take suf.length = suf := by
        have := congrArg (List.take suf.length) hl2
        rw [List.take_left] at this
        exact this
      simp only [checkPairAt] at hcheck
      have hcond1 : (l1.drop mid.length).length ≤ l2.length := hov
      have hcond2 : (l1.drop mid.length == l2.take (l1.drop mid.length).length) = true := by
        have htk : l2.take (l1.drop mid.length).length = l1.drop mid.length := htake_l2
        rw [htk]
        exact beq_self_eq_true _
      simp only [hcond1, hcond2, ↓reduceIte] at hcheck
      have hred : reduceFuel 8 (r1 ++ l2.drop suf.length) =
          reduceFuel 8 (l1.take mid.length ++ r2) := by
        simpa [suf] using hcheck
      obtain ⟨w0, hw1, hw2⟩ := join_of_reduceFuel hred
      refine ⟨p1 ++ w0 ++ s2, ?_, ?_⟩
      · have hv1_eq : v1 = p1 ++ (r1 ++ l2.drop suf.length) ++ s2 := by
          rw [hv1, hs1]
          simp [List.append_assoc]
        rw [hv1_eq]
        exact rewriteStar_ctx (S := counterSRS) p1 s2 hw1
      · have hv2_eq : v2 = p1 ++ (l1.take mid.length ++ r2) ++ s2 := by
          rw [hv2, hp2', htake_l1]
          simp [List.append_assoc]
        rw [hv2_eq]
        exact rewriteStar_ctx (S := counterSRS) p1 s2 hw2
    · have hl2_le : l2.length ≤ suf.length := Nat.le_of_lt (Nat.lt_of_not_le hov)
      obtain ⟨hsuf_eq, hs2⟩ := list_split_of_append_eq hsuf' hl2_le
      have htake_suf : suf.take l2.length = l2 := by
        have := congrArg (List.take l2.length) hsuf_eq
        rw [List.take_left] at this
        exact this
      simp only [checkPairAt] at hcheck
      have hcond1 : ¬ (l1.drop mid.length).length ≤ l2.length := hov
      have hcond2 : ((l1.drop mid.length).take l2.length == l2) = true := by
        have htk : (l1.drop mid.length).take l2.length = l2 := htake_suf
        rw [htk]
        exact beq_self_eq_true _
      simp only [hcond1, hcond2, ↓reduceIte] at hcheck
      have hred : reduceFuel 8 r1 =
          reduceFuel 8 (l1.take mid.length ++ r2 ++ suf.drop l2.length) := by
        simpa [suf] using hcheck
      obtain ⟨w0, hw1, hw2⟩ := join_of_reduceFuel hred
      refine ⟨p1 ++ w0 ++ s1, ?_, ?_⟩
      · rw [hv1]
        exact rewriteStar_ctx (S := counterSRS) p1 s1 hw1
      · have hv2_eq : v2 = p1 ++ (l1.take mid.length ++ r2 ++ suf.drop l2.length) ++ s1 := by
          rw [hv2, hp2', hs2, htake_l1]
          simp [List.append_assoc]
        rw [hv2_eq]
        exact rewriteStar_ctx (S := counterSRS) p1 s1 hw2

theorem counterSRS_isLocallyConfluent : isLocallyConfluent counterSRS := by
  intro u v1 v2 h1 h2
  rcases h1 with ⟨p1, s1, l1, r1, hr1, hu1, hv1⟩
  rcases h2 with ⟨p2, s2, l2, r2, hr2, hu2, hv2⟩
  by_cases hle : p1.length ≤ p2.length
  · exact ordered_local_confluence hr1 hr2 hu1 hv1 hu2 hv2 hle
  · have hle2 : p2.length ≤ p1.length := Nat.le_of_lt (Nat.lt_of_not_le hle)
    obtain ⟨w, hw2, hw1⟩ := ordered_local_confluence hr2 hr1 hu2 hv2 hu1 hv1 hle2
    exact ⟨w, hw1, hw2⟩

theorem counterSRS_isConfluent : isConfluent counterSRS :=
  newman counterSRS_isLengthReducing counterSRS_isLocallyConfluent

/-! Part 4: Group presentation (`presentsGroup counterSRS`) -/

def letterInv (x : Letter) : Word :=
  if x == la then [la, la]
  else if x == lb then [la, la, lc, lb, la, la, lc]
  else [la, la, lc, la, la]

def wordInv : Word → Word
  | [] => []
  | x :: xs => wordInv xs ++ letterInv x

theorem thueCong_of_reduceFuel_eq {k : Nat} {u v : Word}
    (h : reduceFuel k u = v) : ThueCong counterSRS u v := by
  rw [← h]
  exact thueCong_of_rewriteStar (reduceFuel_sound k u)

theorem inv_la_R : ThueCong counterSRS ([la] ++ letterInv la) [] :=
  thueCong_of_reduceFuel_eq (k := 8) (v := ([] : Word)) rfl

theorem inv_la_L : ThueCong counterSRS (letterInv la ++ [la]) [] :=
  thueCong_of_reduceFuel_eq (k := 8) (v := ([] : Word)) rfl

theorem inv_lb_R : ThueCong counterSRS ([lb] ++ letterInv lb) [] :=
  thueCong_of_reduceFuel_eq (k := 8) (v := ([] : Word)) rfl

theorem inv_lb_L : ThueCong counterSRS (letterInv lb ++ [lb]) [] :=
  thueCong_of_reduceFuel_eq (k := 8) (v := ([] : Word)) rfl

theorem inv_lc_R : ThueCong counterSRS ([lc] ++ letterInv lc) [] :=
  thueCong_of_reduceFuel_eq (k := 8) (v := ([] : Word)) rfl

theorem inv_lc_L : ThueCong counterSRS (letterInv lc ++ [lc]) [] :=
  thueCong_of_reduceFuel_eq (k := 8) (v := ([] : Word)) rfl

theorem letterInv_spec (x : Letter) :
    ThueCong counterSRS ([x] ++ letterInv x) [] ∧
    ThueCong counterSRS (letterInv x ++ [x]) [] := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact ⟨inv_la_R, inv_la_L⟩
  | 1, _ => exact ⟨inv_lb_R, inv_lb_L⟩
  | 2, _ => exact ⟨inv_lc_R, inv_lc_L⟩

theorem wordInv_spec : ∀ u : Word,
    ThueCong counterSRS (u ++ wordInv u) [] ∧
    ThueCong counterSRS (wordInv u ++ u) [] := by
  intro u
  induction u with
  | nil => exact ⟨ThueCong.refl [], ThueCong.refl []⟩
  | cons x xs ih =>
    obtain ⟨ihR, ihL⟩ := ih
    obtain ⟨hxR, hxL⟩ := letterInv_spec x
    constructor
    · have hmid : ThueCong counterSRS (([x] : Word) ++ (xs ++ wordInv xs) ++ letterInv x)
          (([x] : Word) ++ ([] : Word) ++ letterInv x) :=
        thueCong_ctx (S := counterSRS) ([x] : Word) (letterInv x) ihR
      have hL : ([x] : Word) ++ (xs ++ wordInv xs) ++ letterInv x =
          (x :: xs) ++ wordInv (x :: xs) := by
        simp [wordInv, List.append_assoc]
      have hR : ([x] : Word) ++ ([] : Word) ++ letterInv x = [x] ++ letterInv x := by simp
      rw [hL, hR] at hmid
      exact ThueCong.trans hmid hxR
    · have hmid : ThueCong counterSRS (wordInv xs ++ (letterInv x ++ [x]) ++ xs)
          (wordInv xs ++ ([] : Word) ++ xs) :=
        thueCong_ctx (S := counterSRS) (wordInv xs) xs hxL
      have hL : wordInv xs ++ (letterInv x ++ [x]) ++ xs = wordInv (x :: xs) ++ (x :: xs) := by
        simp [wordInv, List.append_assoc]
      have hR : wordInv xs ++ ([] : Word) ++ xs = wordInv xs ++ xs := by simp
      rw [hL, hR] at hmid
      exact ThueCong.trans hmid ihL

theorem counterSRS_presentsGroup : presentsGroup counterSRS :=
  fun u => ⟨wordInv u, wordInv_spec u⟩

/-! Part 5: Non-plainness witnesses inside `counterSRS` -/

def powList {α : Type} (u : List α) : Nat → List α
  | 0 => []
  | n + 1 => u ++ powList u n

def wR : Word := [la]
def wS : Word := [lb, la, la, lc, la]
def wT : Word := [la, la, lb]

theorem wR_pow3 : ThueCong counterSRS (powList wR 3) [] :=
  thueCong_of_reduceFuel_eq (k := 8) (v := ([] : Word)) rfl

theorem wS_pow2 : ThueCong counterSRS (powList wS 2) [] :=
  thueCong_of_reduceFuel_eq (k := 8) (v := ([] : Word)) rfl

theorem wT_pow3 : ThueCong counterSRS (powList wT 3) [] :=
  thueCong_of_reduceFuel_eq (k := 8) (v := ([] : Word)) rfl

theorem wRS_pow2 : ThueCong counterSRS (powList (wR ++ wS) 2) [] :=
  thueCong_of_reduceFuel_eq (k := 8) (v := ([] : Word)) rfl

theorem wST_pow2 : ThueCong counterSRS (powList (wS ++ wT) 2) [] :=
  thueCong_of_reduceFuel_eq (k := 8) (v := ([] : Word)) rfl

theorem wRT_eq_b : ThueCong counterSRS (wR ++ wT) [lb] :=
  thueCong_of_reduceFuel_eq (k := 8) (v := ([lb] : Word)) rfl

theorem irred_of_reduceOnce_none {w : Word} (h : reduceOnce w = none) :
    isIrreducible counterSRS w := by
  intro v hstep
  rcases hstep with ⟨p, s, l, r, hr, hw, _⟩
  have hno : ∀ rs : List (Word × Word), reduceOnceRules rs w = none →
      ∀ rule ∈ rs, applyRuleAt rule.1 rule.2 w = none := by
    intro rs
    induction rs with
    | nil => intro _ _ hmem; simp at hmem
    | cons hd tl ih =>
      intro hnone rule hmem
      rcases hd with ⟨l0, r0⟩
      simp only [reduceOnceRules] at hnone
      cases ha : applyRuleAt l0 r0 w with
      | some _ => rw [ha] at hnone; simp at hnone
      | none =>
        rw [ha] at hnone
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact ha
        · exact ih hnone rule htl
  let p' : Word := p
  let s' : Word := s
  let l' : Word := l
  let r' : Word := r
  have happ : applyRuleAt l' r' w = none := hno rules23 h (l', r') hr
  have hmatch_self : ∀ xs ys : Word, matchPrefix xs (xs ++ ys) = some ys := by
    intro xs
    induction xs with
    | nil => intro ys; rfl
    | cons x xs ih => intro ys; simp [matchPrefix, ih]
  have hnot_none : ∀ pref : Word, applyRuleAt l' r' (pref ++ l' ++ s') ≠ none := by
    intro pref
    induction pref with
    | nil =>
      simp only [List.nil_append]
      cases hls : l' ++ s' with
      | nil =>
        simp only [applyRuleAt]
        have hm := hmatch_self l' s'
        rw [hls] at hm
        rw [hm]
        simp
      | cons y ys =>
        simp only [applyRuleAt]
        have hm := hmatch_self l' s'
        rw [hls] at hm
        rw [hm]
        simp
    | cons x xs ih =>
      simp only [List.cons_append, applyRuleAt]
      cases hm : matchPrefix l' (x :: (xs ++ l' ++ s')) with
      | some suf => simp
      | none =>
        cases ha : applyRuleAt l' r' (xs ++ l' ++ s') with
        | none => exact False.elim (ih ha)
        | some ys => simp
  have hw' : w = p' ++ l' ++ s' := hw
  rw [hw'] at happ
  exact hnot_none p' happ

theorem irred_nil : isIrreducible counterSRS [] :=
  irred_of_reduceOnce_none (by decide)

theorem irred_wR : isIrreducible counterSRS wR :=
  irred_of_reduceOnce_none (by decide)

theorem irred_wS : isIrreducible counterSRS wS :=
  irred_of_reduceOnce_none (by decide)

theorem irred_wT : isIrreducible counterSRS wT :=
  irred_of_reduceOnce_none (by decide)

theorem not_thueCong_wR_nil : ¬ ThueCong counterSRS wR [] := by
  intro h
  have := thueCong_eq_of_irred counterSRS_isConfluent irred_wR irred_nil h
  simp [wR] at this

theorem not_thueCong_wS_nil : ¬ ThueCong counterSRS wS [] := by
  intro h
  have := thueCong_eq_of_irred counterSRS_isConfluent irred_wS irred_nil h
  simp [wS] at this

theorem not_thueCong_wT_nil : ¬ ThueCong counterSRS wT [] := by
  intro h
  have := thueCong_eq_of_irred counterSRS_isConfluent irred_wT irred_nil h
  simp [wT] at this

theorem rules23_has_non_lb_ok :
    rules23.all (fun p => p.1.any (fun x => x != lb)) = true := by decide

theorem rules23_has_non_lb :
    ∀ rule ∈ counterSRS.rules, ∃ x ∈ rule.1, x ≠ lb := by
  intro rule hmem
  have h1 := List.all_eq_true.mp rules23_has_non_lb_ok rule hmem
  obtain ⟨x, hx1, hx2⟩ := List.any_eq_true.mp h1
  exact ⟨x, hx1, fun h => by subst h; simp at hx2⟩

theorem irred_pow_lb (n : Nat) : isIrreducible counterSRS (powList [lb] n) := by
  intro v hstep
  rcases hstep with ⟨p, s, l, r, hr, hw, _⟩
  obtain ⟨x, hxl, hne⟩ := rules23_has_non_lb (l, r) hr
  have hx_in : x ∈ p ++ l ++ s := by simp [hxl]
  have hw' : powList [lb] n = p ++ l ++ s := hw
  have hx_pow : x ∈ powList [lb] n := hw' ▸ hx_in
  have hall_lb : ∀ m : Nat, ∀ y ∈ powList [lb] m, y = lb := by
    intro m
    induction m with
    | zero => intro y hy; simp [powList] at hy
    | succ m ih =>
      intro y hy
      simp only [powList, List.cons_append, List.nil_append, List.mem_cons] at hy
      rcases hy with rfl | hrest
      · rfl
      · exact ih y hrest
  exact hne (hall_lb n x hx_pow)

theorem powList_congr {S : FiniteSRS} {u v : List (Fin S.alphabetSize)}
    (h : ThueCong S u v) : ∀ n : Nat, ThueCong S (powList u n) (powList v n) := by
  intro n
  induction n with
  | zero => exact ThueCong.refl []
  | succ n ih => exact thueCong_append h ih

theorem not_thueCong_wRT_pow_nil (n : Nat) (hn : 1 ≤ n) :
    ¬ ThueCong counterSRS (powList (wR ++ wT) n) [] := by
  intro h
  have h1 : ThueCong counterSRS (powList [lb] n) (powList (wR ++ wT) n) :=
    ThueCong.symm (powList_congr wRT_eq_b n)
  have h2 : ThueCong counterSRS (powList [lb] n) [] := ThueCong.trans h1 h
  have heq := thueCong_eq_of_irred counterSRS_isConfluent (irred_pow_lb n) irred_nil h2
  cases n with
  | zero => omega
  | succ m => simp [powList] at heq

/-! Part 6: Free-product normal form and finite-order transitivity in plain groups -/

section PlainGroupTheory

variable (factors : List FinGroupFactor) (r : Nat)

abbrev PLet := PlainLetter factors r
abbrev PWord := List (PLet factors r)

/-! 6.1: Every element in a `FinGroupFactor` has finite order -/

def finPow (F : FinGroupFactor) (x : Fin F.card) : Nat → Fin F.card
  | 0 => F.one
  | n + 1 => F.mul x (finPow F x n)

theorem finPow_add (F : FinGroupFactor) (x : Fin F.card) :
    ∀ a b : Nat, finPow F x (a + b) = F.mul (finPow F x a) (finPow F x b) := by
  intro a
  induction a with
  | zero =>
    intro b
    simp [finPow, F.one_mul]
  | succ a ih =>
    intro b
    rw [Nat.succ_add, finPow, finPow, ih b, F.mul_assoc]

theorem fin_mul_left_cancel (F : FinGroupFactor) (a b c : Fin F.card)
    (h : F.mul a b = F.mul a c) : b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, F.inv_mul, F.one_mul, F.one_mul] at h1
  exact h1

theorem fin_pigeonhole : ∀ n : Nat, ∀ f : Nat → Nat,
    (∀ i, i ≤ n → f i < n) → ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  intro n
  induction n with
  | zero =>
    intro f hf
    have := hf 0 (Nat.le_refl 0)
    omega
  | succ n ih =>
    intro f hf
    by_cases hhit : ∃ i, i ≤ n ∧ f i = f (n + 1)
    · rcases hhit with ⟨i, hi, heq⟩
      exact ⟨i, n + 1, Nat.lt_succ_of_le hi, Nat.le_refl _, heq⟩
    · have hne : ∀ i, i ≤ n → f i ≠ f (n + 1) := by
        intro i hi heq
        exact hhit ⟨i, hi, heq⟩
      let g : Nat → Nat := fun i => if f i < f (n + 1) then f i else f i - 1
      have hg : ∀ i, i ≤ n → g i < n := by
        intro i hi
        have hlt := hf i (Nat.le_succ_of_le hi)
        have hlt_last := hf (n + 1) (Nat.le_refl _)
        have hne_i := hne i hi
        dsimp only [g]
        split <;> omega
      obtain ⟨i, j, hij, hj, hgeq⟩ := ih g hg
      have hfi_ne := hne i (Nat.le_trans (Nat.le_of_lt hij) hj)
      have hfj_ne := hne j hj
      have hfeq : f i = f j := by
        dsimp only [g] at hgeq
        split at hgeq <;> split at hgeq <;> omega
      exact ⟨i, j, hij, Nat.le_succ_of_le hj, hfeq⟩

theorem finGroup_has_order (F : FinGroupFactor) (x : Fin F.card) :
    ∃ k : Nat, 1 ≤ k ∧ finPow F x k = F.one := by
  let f : Nat → Nat := fun i => (finPow F x i).val
  have hf : ∀ i, i ≤ F.card → f i < F.card := fun i _ => (finPow F x i).isLt
  obtain ⟨i, j, hij, _, hval⟩ := fin_pigeonhole F.card f hf
  have hpow : finPow F x i = finPow F x j := Fin.ext hval
  have hj_eq : j = i + (j - i) := by omega
  rw [hj_eq, finPow_add] at hpow
  have h1 : F.mul (finPow F x i) F.one = F.mul (finPow F x i) (finPow F x (j - i)) := by
    rw [F.mul_one]
    exact hpow
  have hres := fin_mul_left_cancel F (finPow F x i) F.one (finPow F x (j - i)) h1
  exact ⟨j - i, by omega, hres.symm⟩

/-! 6.2: Van der Waerden normal form for `PlainCong` -/

theorem my_if_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem my_if_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

theorem my_dif_pos {α : Type} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (h : c) :
    (dite c t e) = t h := by
  split
  · rfl
  · contradiction

theorem my_dif_neg {α : Type} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (h : ¬ c) :
    (dite c t e) = e h := by
  split
  · contradiction
  · rfl

def isNonId : PLet factors r → Prop
  | .finElem i x => x ≠ (factors[i]).one
  | .zGen _ _ => True

def notSameFactor : PLet factors r → PLet factors r → Prop
  | .finElem i _, .finElem j _ => i ≠ j
  | .zGen i b1, .zGen j b2 => ¬ (i = j ∧ b1 = !b2)
  | _, _ => True

def isReduced : PWord factors r → Prop
  | [] => True
  | [a] => isNonId factors r a
  | a :: b :: rest =>
    isNonId factors r a ∧ notSameFactor factors r a b ∧ isReduced (b :: rest)

def mulLetter : PLet factors r → PWord factors r → PWord factors r
  | .finElem i x, [] =>
    if x = (factors[i]).one then [] else [.finElem i x]
  | .finElem i x, .finElem j y :: rest =>
    if x = (factors[i]).one then
      .finElem j y :: rest
    else if h : i = j then
      let prod := (factors[i]).mul x (h ▸ y)
      if prod = (factors[i]).one then rest
      else .finElem i prod :: rest
    else
      .finElem i x :: .finElem j y :: rest
  | .finElem i x, .zGen j b :: rest =>
    if x = (factors[i]).one then
      .zGen j b :: rest
    else
      .finElem i x :: .zGen j b :: rest
  | .zGen i b, [] =>
    [.zGen i b]
  | .zGen i b, .finElem j y :: rest =>
    .zGen i b :: .finElem j y :: rest
  | .zGen i b, .zGen j b' :: rest =>
    if i = j ∧ b = !b' then rest
    else .zGen i b :: .zGen j b' :: rest

theorem isReduced_tail {a : PLet factors r} {w : PWord factors r}
    (h : isReduced factors r (a :: w)) : isReduced factors r w := by
  cases w with
  | nil => trivial
  | cons b rest => exact h.2.2

theorem isReduced_fin_replace {i : Fin factors.length} {x y : Fin (factors[i]).card}
    {rest : PWord factors r} (hx : x ≠ (factors[i]).one)
    (h : isReduced factors r (.finElem i y :: rest)) :
    isReduced factors r (.finElem i x :: rest) := by
  cases rest with
  | nil => exact hx
  | cons c cs =>
    refine ⟨hx, ?_, h.2.2⟩
    cases c with
    | finElem k z => exact h.2.1
    | zGen _ _ => trivial

theorem mulLetter_reduced (a : PLet factors r) (w : PWord factors r)
    (hw : isReduced factors r w) : isReduced factors r (mulLetter factors r a w) := by
  cases a with
  | finElem i x =>
    cases w with
    | nil =>
      dsimp only [mulLetter]
      by_cases hx : x = (factors[i]).one
      · rw [my_if_pos hx]; trivial
      · rw [my_if_neg hx]; exact hx
    | cons b rest =>
      cases b with
      | finElem j y =>
        dsimp only [mulLetter]
        by_cases hx : x = (factors[i]).one
        · rw [my_if_pos hx]; exact hw
        · rw [my_if_neg hx]
          by_cases hij : i = j
          · subst hij
            rw [my_dif_pos rfl]
            dsimp only
            by_cases hp : (factors[i]).mul x y = (factors[i]).one
            · rw [my_if_pos hp]
              exact isReduced_tail factors r hw
            · rw [my_if_neg hp]
              exact isReduced_fin_replace factors r hp hw
          · rw [my_dif_neg hij]
            exact ⟨hx, hij, hw⟩
      | zGen j b' =>
        dsimp only [mulLetter]
        by_cases hx : x = (factors[i]).one
        · rw [my_if_pos hx]; exact hw
        · rw [my_if_neg hx]
          exact ⟨hx, trivial, hw⟩
  | zGen i b =>
    cases w with
    | nil => trivial
    | cons c rest =>
      cases c with
      | finElem j y => exact ⟨trivial, trivial, hw⟩
      | zGen j b' =>
        dsimp only [mulLetter]
        by_cases hc : i = j ∧ b = !b'
        · rw [my_if_pos hc]
          exact isReduced_tail factors r hw
        · rw [my_if_neg hc]
          exact ⟨trivial, hc, hw⟩

theorem mulLetter_finOne (i : Fin factors.length) (w : PWord factors r) :
    mulLetter factors r (.finElem i (factors[i]).one) w = w := by
  cases w with
  | nil => dsimp only [mulLetter]; exact my_if_pos rfl
  | cons b rest =>
    cases b with
    | finElem _ _ => dsimp only [mulLetter]; exact my_if_pos rfl
    | zGen _ _ => dsimp only [mulLetter]; exact my_if_pos rfl

theorem mulLetter_finMul (i : Fin factors.length) (x y : Fin (factors[i]).card)
    (w : PWord factors r) (hw : isReduced factors r w) :
    mulLetter factors r (.finElem i x) (mulLetter factors r (.finElem i y) w) =
    mulLetter factors r (.finElem i ((factors[i]).mul x y)) w := by
  by_cases hx : x = (factors[i]).one
  · subst hx
    rw [(factors[i]).one_mul, mulLetter_finOne]
  · by_cases hy : y = (factors[i]).one
    · subst hy
      rw [(factors[i]).mul_one, mulLetter_finOne]
    · cases w with
      | nil =>
        dsimp only [mulLetter]
        rw [my_if_neg hy]
        dsimp only [mulLetter]
        rw [my_if_neg hx, my_dif_pos rfl]
      | cons b rest =>
        cases b with
        | finElem j z =>
          by_cases hij : i = j
          · subst hij
            dsimp only [mulLetter]
            rw [my_if_neg hy, my_dif_pos rfl]
            by_cases hyz : (factors[i]).mul y z = (factors[i]).one
            · rw [my_if_pos hyz]
              have hxyz : (factors[i]).mul ((factors[i]).mul x y) z = x := by
                rw [(factors[i]).mul_assoc, hyz, (factors[i]).mul_one]
              by_cases hxy : (factors[i]).mul x y = (factors[i]).one
              · rw [my_if_pos hxy]
                have hz_eq_x : z = x := by
                  rw [hxy, (factors[i]).one_mul] at hxyz
                  exact hxyz
                subst hz_eq_x
                cases rest with
                | nil =>
                  dsimp only [mulLetter]
                  rw [my_if_neg hx]
                | cons c cs =>
                  cases c with
                  | finElem k u =>
                    have hik : i ≠ k := hw.2.1
                    dsimp only [mulLetter]
                    rw [my_if_neg hx, my_dif_neg hik]
                  | zGen _ _ =>
                    dsimp only [mulLetter]
                    rw [my_if_neg hx]
              · rw [my_if_neg hxy, my_dif_pos rfl]
                rw [hxyz, my_if_neg hx]
                cases rest with
                | nil =>
                  dsimp only [mulLetter]
                  rw [my_if_neg hx]
                | cons c cs =>
                  cases c with
                  | finElem k u =>
                    have hik : i ≠ k := hw.2.1
                    dsimp only [mulLetter]
                    rw [my_if_neg hx, my_dif_neg hik]
                  | zGen _ _ =>
                    dsimp only [mulLetter]
                    rw [my_if_neg hx]
            · rw [my_if_neg hyz]
              dsimp only [mulLetter]
              rw [my_if_neg hx, my_dif_pos rfl]
              by_cases hxy : (factors[i]).mul x y = (factors[i]).one
              · rw [my_if_pos hxy]
                have hprod : (factors[i]).mul x ((factors[i]).mul y z) = z := by
                  rw [← (factors[i]).mul_assoc, hxy, (factors[i]).one_mul]
                have hz_ne : z ≠ (factors[i]).one := by
                  cases rest with
                  | nil => exact hw
                  | cons _ _ => exact hw.1
                rw [hprod, my_if_neg hz_ne]
              · rw [my_if_neg hxy, my_dif_pos rfl]
                rw [(factors[i]).mul_assoc]
          · dsimp only [mulLetter]
            rw [my_if_neg hy, my_dif_neg hij]
            dsimp only [mulLetter]
            rw [my_if_neg hx, my_dif_pos rfl]
            by_cases hxy : (factors[i]).mul x y = (factors[i]).one
            · rw [my_if_pos hxy,
                  my_if_pos hxy]
            · rw [my_if_neg hxy,
                  my_if_neg hxy, my_dif_neg hij]
        | zGen j b' =>
          dsimp only [mulLetter]
          rw [my_if_neg hy]
          dsimp only [mulLetter]
          rw [my_if_neg hx, my_dif_pos rfl]

theorem mulLetter_zCancelPos (j : Fin r) (w : PWord factors r) (hw : isReduced factors r w) :
    mulLetter factors r (.zGen j true) (mulLetter factors r (.zGen j false) w) = w := by
  cases w with
  | nil =>
    dsimp only [mulLetter]
    exact my_if_pos ⟨rfl, rfl⟩
  | cons c rest =>
    cases c with
    | finElem _ _ =>
      dsimp only [mulLetter]
      exact my_if_pos ⟨rfl, rfl⟩
    | zGen k b =>
      by_cases hjk : j = k ∧ b = true
      · rcases hjk with ⟨rfl, rfl⟩
        dsimp only [mulLetter]
        rw [my_if_pos ⟨rfl, rfl⟩]
        cases rest with
        | nil => rfl
        | cons d ds =>
          cases d with
          | finElem _ _ => rfl
          | zGen m bm =>
            have hns : ¬ (j = m ∧ true = !bm) := hw.2.1
            dsimp only [mulLetter]
            exact my_if_neg hns
      · have hcond : ¬ (j = k ∧ false = !b) := by
          intro ⟨h1, h2⟩
          cases b <;> simp at h2
          exact hjk ⟨h1, rfl⟩
        dsimp only [mulLetter]
        rw [my_if_neg hcond]
        dsimp only [mulLetter]
        exact my_if_pos ⟨rfl, rfl⟩

theorem mulLetter_zCancelNeg (j : Fin r) (w : PWord factors r) (hw : isReduced factors r w) :
    mulLetter factors r (.zGen j false) (mulLetter factors r (.zGen j true) w) = w := by
  cases w with
  | nil =>
    dsimp only [mulLetter]
    exact my_if_pos ⟨rfl, rfl⟩
  | cons c rest =>
    cases c with
    | finElem _ _ =>
      dsimp only [mulLetter]
      exact my_if_pos ⟨rfl, rfl⟩
    | zGen k b =>
      by_cases hjk : j = k ∧ b = false
      · rcases hjk with ⟨rfl, rfl⟩
        dsimp only [mulLetter]
        rw [my_if_pos ⟨rfl, rfl⟩]
        cases rest with
        | nil => rfl
        | cons d ds =>
          cases d with
          | finElem _ _ => rfl
          | zGen m bm =>
            have hns : ¬ (j = m ∧ false = !bm) := hw.2.1
            dsimp only [mulLetter]
            exact my_if_neg hns
      · have hcond : ¬ (j = k ∧ true = !b) := by
          intro ⟨h1, h2⟩
          cases b <;> simp at h2
          exact hjk ⟨h1, rfl⟩
        dsimp only [mulLetter]
        rw [my_if_neg hcond]
        dsimp only [mulLetter]
        exact my_if_pos ⟨rfl, rfl⟩

def evalWord (u w : PWord factors r) : PWord factors r :=
  u.foldr (mulLetter factors r) w

theorem evalWord_nil (w : PWord factors r) : evalWord factors r [] w = w := rfl

theorem evalWord_cons (a : PLet factors r) (u w : PWord factors r) :
    evalWord factors r (a :: u) w = mulLetter factors r a (evalWord factors r u w) := rfl

theorem evalWord_append (u v w : PWord factors r) :
    evalWord factors r (u ++ v) w = evalWord factors r u (evalWord factors r v w) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [evalWord_cons, ih]

theorem evalWord_reduced (u w : PWord factors r) (hw : isReduced factors r w) :
    isReduced factors r (evalWord factors r u w) := by
  induction u with
  | nil => exact hw
  | cons a u ih => exact mulLetter_reduced factors r a _ ih

theorem plainCong_evalWord {u v : PWord factors r} (h : PlainCong factors r u v) :
    ∀ w : PWord factors r, isReduced factors r w →
      evalWord factors r u w = evalWord factors r v w := by
  induction h with
  | refl _ => intro _ _; rfl
  | symm _ ih => intro w hw; exact (ih w hw).symm
  | trans _ _ ih1 ih2 => intro w hw; exact (ih1 w hw).trans (ih2 w hw)
  | ctx p s _ ih =>
    intro w hw
    simp only [evalWord_append]
    rw [ih (evalWord factors r s w) (evalWord_reduced factors r s w hw)]
  | finOne i =>
    intro w _
    exact mulLetter_finOne factors r i w
  | finMul i x y =>
    intro w hw
    exact mulLetter_finMul factors r i x y w hw
  | zCancelPos j =>
    intro w hw
    exact mulLetter_zCancelPos factors r j w hw
  | zCancelNeg j =>
    intro w hw
    exact mulLetter_zCancelNeg factors r j w hw

def normForm (u : PWord factors r) : PWord factors r := evalWord factors r u []

theorem normForm_reduced (u : PWord factors r) : isReduced factors r (normForm factors r u) :=
  evalWord_reduced factors r u [] trivial

theorem plainCong_normForm {u v : PWord factors r} (h : PlainCong factors r u v) :
    normForm factors r u = normForm factors r v :=
  plainCong_evalWord factors r h [] trivial

theorem mulLetter_of_reduced {a : PLet factors r} {w : PWord factors r}
    (h : isReduced factors r (a :: w)) : mulLetter factors r a w = a :: w := by
  cases a with
  | finElem i x =>
    cases w with
    | nil =>
      have hx : x ≠ (factors[i]).one := h
      dsimp only [mulLetter]
      exact my_if_neg hx
    | cons b rest =>
      have hx : x ≠ (factors[i]).one := h.1
      cases b with
      | finElem j y =>
        have hij : i ≠ j := h.2.1
        dsimp only [mulLetter]
        rw [my_if_neg hx, my_dif_neg hij]
      | zGen j b' =>
        dsimp only [mulLetter]
        exact my_if_neg hx
  | zGen i b =>
    cases w with
    | nil => rfl
    | cons c rest =>
      cases c with
      | finElem j y => rfl
      | zGen j b' =>
        have hns : ¬ (i = j ∧ b = !b') := h.2.1
        dsimp only [mulLetter]
        exact my_if_neg hns

theorem normForm_of_reduced {w : PWord factors r} (hw : isReduced factors r w) :
    normForm factors r w = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    rw [normForm, evalWord_cons]
    have hrest : evalWord factors r rest [] = rest := ih (isReduced_tail factors r hw)
    rw [hrest]
    exact mulLetter_of_reduced factors r hw

theorem plainCong_mulLetter (a : PLet factors r) (w : PWord factors r) :
    PlainCong factors r (a :: w) (mulLetter factors r a w) := by
  cases a with
  | finElem i x =>
    cases w with
    | nil =>
      dsimp only [mulLetter]
      by_cases hx : x = (factors[i]).one
      · rw [my_if_pos hx]
        subst hx
        exact PlainCong.finOne i
      · rw [my_if_neg hx]
        exact PlainCong.refl _
    | cons b rest =>
      cases b with
      | finElem j y =>
        dsimp only [mulLetter]
        by_cases hx : x = (factors[i]).one
        · rw [my_if_pos hx]
          subst hx
          have h1 := PlainCong.ctx [] (.finElem j y :: rest)
            (PlainCong.finOne (factors := factors) (r := r) i)
          simpa using h1
        · rw [my_if_neg hx]
          by_cases hij : i = j
          · subst hij
            rw [my_dif_pos rfl]
            dsimp only
            have hmul := PlainCong.ctx [] rest
              (PlainCong.finMul (factors := factors) (r := r) i x y)
            simp only [List.nil_append, List.cons_append] at hmul
            by_cases hp : (factors[i]).mul x y = (factors[i]).one
            · rw [my_if_pos hp]
              rw [hp] at hmul
              have hone := PlainCong.ctx [] rest
                (PlainCong.finOne (factors := factors) (r := r) i)
              simp only [List.nil_append, List.cons_append] at hone
              exact PlainCong.trans hmul hone
            · rw [my_if_neg hp]
              exact hmul
          · rw [my_dif_neg hij]
            exact PlainCong.refl _
      | zGen j b' =>
        dsimp only [mulLetter]
        by_cases hx : x = (factors[i]).one
        · rw [my_if_pos hx]
          subst hx
          have h1 := PlainCong.ctx [] (.zGen j b' :: rest)
            (PlainCong.finOne (factors := factors) (r := r) i)
          simpa using h1
        · rw [my_if_neg hx]
          exact PlainCong.refl _
  | zGen i b =>
    cases w with
    | nil => exact PlainCong.refl _
    | cons c rest =>
      cases c with
      | finElem _ _ => exact PlainCong.refl _
      | zGen j b' =>
        dsimp only [mulLetter]
        by_cases hc : i = j ∧ b = !b'
        · rw [my_if_pos hc]
          rcases hc with ⟨rfl, hb⟩
          subst hb
          cases b'
          · have h1 := PlainCong.ctx [] rest
              (PlainCong.zCancelPos (factors := factors) (r := r) i)
            simpa using h1
          · have h1 := PlainCong.ctx [] rest
              (PlainCong.zCancelNeg (factors := factors) (r := r) i)
            simpa using h1
        · rw [my_if_neg hc]
          exact PlainCong.refl _

theorem plainCong_append {u1 v1 u2 v2 : PWord factors r}
    (h1 : PlainCong factors r u1 v1) (h2 : PlainCong factors r u2 v2) :
    PlainCong factors r (u1 ++ u2) (v1 ++ v2) := by
  have ha : PlainCong factors r (u1 ++ u2) (v1 ++ u2) := by
    have := PlainCong.ctx [] u2 h1
    simpa using this
  have hb : PlainCong factors r (v1 ++ u2) (v1 ++ v2) := by
    have := PlainCong.ctx v1 [] h2
    simpa using this
  exact PlainCong.trans ha hb

theorem plainCong_powList {u v : PWord factors r} (h : PlainCong factors r u v) :
    ∀ n : Nat, PlainCong factors r (powList u n) (powList v n) := by
  intro n
  induction n with
  | zero => exact PlainCong.refl []
  | succ n ih => exact plainCong_append factors r h ih

theorem plainCong_to_normForm (u : PWord factors r) :
    PlainCong factors r u (normForm factors r u) := by
  induction u with
  | nil => exact PlainCong.refl []
  | cons a rest ih =>
    rw [normForm, evalWord_cons]
    have h1 : PlainCong factors r (a :: rest) (a :: normForm factors r rest) := by
      have := PlainCong.ctx [a] [] ih
      simpa using this
    exact PlainCong.trans h1 (plainCong_mulLetter factors r a (normForm factors r rest))

/-! 6.3: Inverses, cyclic reduction, and finite-order classification -/

def invLetter : PLet factors r → PLet factors r
  | .finElem i x => .finElem i ((factors[i]).inv x)
  | .zGen j b => .zGen j (!b)

def invWord : PWord factors r → PWord factors r
  | [] => []
  | a :: rest => invWord rest ++ [invLetter factors r a]

theorem invLetter_invLetter (a : PLet factors r) :
    invLetter factors r (invLetter factors r a) = a := by
  cases a with
  | finElem i x =>
    simp only [invLetter]
    congr 1
    have h2 := (factors[i]).inv_mul ((factors[i]).inv x)
    have h3 : (factors[i]).mul ((factors[i]).inv ((factors[i]).inv x))
        ((factors[i]).mul ((factors[i]).inv x) x) =
        (factors[i]).mul ((factors[i]).inv ((factors[i]).inv x)) (factors[i]).one := by
      rw [(factors[i]).inv_mul]
    rw [← (factors[i]).mul_assoc, h2, (factors[i]).one_mul, (factors[i]).mul_one] at h3
    exact h3.symm
  | zGen j b =>
    cases b <;> rfl

theorem invWord_append (u v : PWord factors r) :
    invWord factors r (u ++ v) = invWord factors r v ++ invWord factors r u := by
  induction u with
  | nil => simp [invWord]
  | cons a rest ih => simp [invWord, ih, List.append_assoc]

theorem invWord_invWord (u : PWord factors r) :
    invWord factors r (invWord factors r u) = u := by
  induction u with
  | nil => rfl
  | cons a rest ih => simp [invWord, invWord_append, ih, invLetter_invLetter]

theorem invWord_length (u : PWord factors r) : (invWord factors r u).length = u.length := by
  induction u with
  | nil => rfl
  | cons a rest ih => simp [invWord, ih]

theorem plainCong_invLetter_right (a : PLet factors r) :
    PlainCong factors r [a, invLetter factors r a] [] := by
  cases a with
  | finElem i x =>
    have h1 := PlainCong.finMul (factors := factors) (r := r) i x ((factors[i]).inv x)
    rw [(factors[i]).mul_inv] at h1
    exact PlainCong.trans h1 (PlainCong.finOne i)
  | zGen j b =>
    cases b
    · exact PlainCong.zCancelNeg j
    · exact PlainCong.zCancelPos j

theorem plainCong_invLetter_left (a : PLet factors r) :
    PlainCong factors r [invLetter factors r a, a] [] := by
  have h := plainCong_invLetter_right factors r (invLetter factors r a)
  rw [invLetter_invLetter] at h
  exact h

theorem plainCong_invWord_right (u : PWord factors r) :
    PlainCong factors r (u ++ invWord factors r u) [] := by
  induction u with
  | nil => exact PlainCong.refl []
  | cons a rest ih =>
    have h1 : PlainCong factors r
        ([a] ++ (rest ++ invWord factors r rest) ++ [invLetter factors r a])
        ([a] ++ [] ++ [invLetter factors r a]) :=
      PlainCong.ctx [a] [invLetter factors r a] ih
    have h2 : [a] ++ (rest ++ invWord factors r rest) ++ [invLetter factors r a] =
        (a :: rest) ++ invWord factors r (a :: rest) := by
      simp [invWord, List.append_assoc]
    have h3 : [a] ++ [] ++ [invLetter factors r a] = [a, invLetter factors r a] := by simp
    rw [h2, h3] at h1
    exact PlainCong.trans h1 (plainCong_invLetter_right factors r a)

theorem plainCong_invWord_left (u : PWord factors r) :
    PlainCong factors r (invWord factors r u ++ u) [] := by
  have h := plainCong_invWord_right factors r (invWord factors r u)
  rw [invWord_invWord] at h
  exact h

theorem isNonId_invLetter {a : PLet factors r} (ha : isNonId factors r a) :
    isNonId factors r (invLetter factors r a) := by
  cases a with
  | finElem i x =>
    intro heq
    have h1 : (factors[i]).mul x ((factors[i]).inv x) = (factors[i]).one := (factors[i]).mul_inv x
    rw [heq, (factors[i]).mul_one] at h1
    exact ha h1
  | zGen _ _ => trivial

theorem notSameFactor_invLetter {a b : PLet factors r} (h : notSameFactor factors r a b) :
    notSameFactor factors r (invLetter factors r b) (invLetter factors r a) := by
  cases a with
  | finElem i x =>
    cases b with
    | finElem j y => exact Ne.symm h
    | zGen _ _ => trivial
  | zGen i b1 =>
    cases b with
    | finElem _ _ => trivial
    | zGen j b2 =>
      intro ⟨hji, hneg⟩
      apply h
      refine ⟨hji.symm, ?_⟩
      cases b1 <;> cases b2 <;> simp_all

theorem isReduced_append_left {u v : PWord factors r}
    (h : isReduced factors r (u ++ v)) : isReduced factors r u := by
  induction u with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases v with
      | nil => exact h
      | cons b bs => exact h.1
    | cons b bs =>
      exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem isReduced_append_right {u v : PWord factors r}
    (h : isReduced factors r (u ++ v)) : isReduced factors r v := by
  induction u with
  | nil => exact h
  | cons a rest ih => exact ih (isReduced_tail factors r h)

theorem isReduced_append_join {u v : PWord factors r}
    (hu : isReduced factors r u) (hv : isReduced factors r v)
    (hjoin : ∀ a b, u.getLast? = some a → v.head? = some b → notSameFactor factors r a b) :
    isReduced factors r (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases v with
      | nil => exact hu
      | cons b bs =>
        exact ⟨hu, hjoin a b rfl rfl, hv⟩
    | cons c cs =>
      refine ⟨hu.1, hu.2.1, ih hu.2.2 ?_⟩
      intro x y hx hy
      exact hjoin x y (by simpa using hx) hy

theorem isReduced_append_boundary {u v : PWord factors r}
    (h : isReduced factors r (u ++ v)) {a b : PLet factors r}
    (ha : u.getLast? = some a) (hb : v.head? = some b) :
    notSameFactor factors r a b := by
  induction u with
  | nil => simp at ha
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at ha
      subst ha
      cases v with
      | nil => simp at hb
      | cons y ys =>
        simp only [List.head?_cons, Option.some.injEq] at hb
        subst hb
        exact h.2.1
    | cons c cs =>
      exact ih h.2.2 (by simpa using ha)

theorem head?_append_of_ne_nil {α : Type} {u v : List α} (hu : u ≠ []) :
    (u ++ v).head? = u.head? := by
  cases u with
  | nil => exact False.elim (hu rfl)
  | cons x xs => rfl

theorem getLast?_append_of_ne_nil {α : Type} {u v : List α} (hv : v ≠ []) :
    (u ++ v).getLast? = v.getLast? := by
  rw [List.getLast?_append]
  cases hv_eq : v.getLast? with
  | none => exact False.elim (hv (List.getLast?_eq_none_iff.mp hv_eq))
  | some x => rfl

theorem invWord_getLast? {u : PWord factors r} {a : PLet factors r}
    (h : u.head? = some a) : (invWord factors r u).getLast? = some (invLetter factors r a) := by
  cases u with
  | nil => simp at h
  | cons x rest =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rw [invWord, getLast?_append_of_ne_nil (by simp)]
    rfl

theorem invWord_reduced {u : PWord factors r} (hu : isReduced factors r u) :
    isReduced factors r (invWord factors r u) := by
  induction u with
  | nil => trivial
  | cons a rest ih =>
    rw [invWord]
    refine isReduced_append_join factors r (ih (isReduced_tail factors r hu)) ?_ ?_
    · cases rest with
      | nil => exact isNonId_invLetter factors r hu
      | cons _ _ => exact isNonId_invLetter factors r hu.1
    · intro x y hx hy
      simp only [List.head?_cons, Option.some.injEq] at hy
      subst hy
      cases rest with
      | nil => simp [invWord] at hx
      | cons b bs =>
        have hgl := invWord_getLast? factors r (u := b :: bs) (a := b) rfl
        rw [hx] at hgl
        simp only [Option.some.injEq] at hgl
        rw [hgl]
        exact notSameFactor_invLetter factors r hu.2.1

def hasFiniteOrder (u : PWord factors r) : Prop :=
  ∃ k : Nat, 1 ≤ k ∧ PlainCong factors r (powList u k) []

theorem powList_conj (u v : PWord factors r) :
    ∀ k : Nat, PlainCong factors r
      (powList (u ++ v ++ invWord factors r u) k)
      (u ++ powList v k ++ invWord factors r u) := by
  intro k
  induction k with
  | zero =>
    simp only [powList, List.append_nil]
    exact PlainCong.symm (plainCong_invWord_right factors r u)
  | succ k ih =>
    simp only [powList]
    have h1 := plainCong_append factors r (PlainCong.refl (u ++ v ++ invWord factors r u)) ih
    have hcancel : PlainCong factors r (invWord factors r u ++ u) [] :=
      plainCong_invWord_left factors r u
    have hmid := PlainCong.ctx (u ++ v) (powList v k ++ invWord factors r u) hcancel
    have hlhs : (u ++ v) ++ (invWord factors r u ++ u) ++ (powList v k ++ invWord factors r u) =
        (u ++ v ++ invWord factors r u) ++ (u ++ powList v k ++ invWord factors r u) := by
      simp [List.append_assoc]
    have hrhs : (u ++ v) ++ [] ++ (powList v k ++ invWord factors r u) =
        u ++ (v ++ powList v k) ++ invWord factors r u := by
      simp [List.append_assoc]
    rw [hlhs, hrhs] at hmid
    exact PlainCong.trans h1 hmid

theorem plainCong_conj_nil_iff (u v : PWord factors r) :
    PlainCong factors r (u ++ v ++ invWord factors r u) [] ↔ PlainCong factors r v [] := by
  constructor
  · intro h
    have h1 := PlainCong.ctx (invWord factors r u) u h
    have hL : PlainCong factors r ((invWord factors r u ++ u) ++ v ++ (invWord factors r u ++ u))
        ([] ++ v ++ []) := by
      have ha := plainCong_append factors r (plainCong_invWord_left factors r u) (PlainCong.refl v)
      exact plainCong_append factors r ha (plainCong_invWord_left factors r u)
    have heq1 : invWord factors r u ++ (u ++ v ++ invWord factors r u) ++ u =
        (invWord factors r u ++ u) ++ v ++ (invWord factors r u ++ u) := by
      simp [List.append_assoc]
    rw [heq1] at h1
    have hR : PlainCong factors r (invWord factors r u ++ [] ++ u) [] := by
      simpa using plainCong_invWord_left factors r u
    have hv := PlainCong.trans (PlainCong.symm hL) (PlainCong.trans h1 hR)
    simpa using hv
  · intro h
    have h1 := PlainCong.ctx u (invWord factors r u) h
    have h2 : PlainCong factors r (u ++ [] ++ invWord factors r u) [] := by
      simpa using plainCong_invWord_right factors r u
    exact PlainCong.trans h1 h2

theorem hasFiniteOrder_congr {u v : PWord factors r} (h : PlainCong factors r u v) :
    hasFiniteOrder factors r u ↔ hasFiniteOrder factors r v := by
  constructor
  · rintro ⟨k, hk, hpow⟩
    exact ⟨k, hk, PlainCong.trans (plainCong_powList factors r (PlainCong.symm h) k) hpow⟩
  · rintro ⟨k, hk, hpow⟩
    exact ⟨k, hk, PlainCong.trans (plainCong_powList factors r h k) hpow⟩

theorem hasFiniteOrder_conj (u v : PWord factors r) :
    hasFiniteOrder factors r (u ++ v ++ invWord factors r u) ↔ hasFiniteOrder factors r v := by
  constructor
  · rintro ⟨k, hk, hpow⟩
    have h1 := PlainCong.trans (PlainCong.symm (powList_conj factors r u v k)) hpow
    exact ⟨k, hk, (plainCong_conj_nil_iff factors r u (powList v k)).mp h1⟩
  · rintro ⟨k, hk, hpow⟩
    have h1 := (plainCong_conj_nil_iff factors r u (powList v k)).mpr hpow
    exact ⟨k, hk, PlainCong.trans (powList_conj factors r u v k) h1⟩

theorem hasFiniteOrder_swap (u v : PWord factors r) :
    hasFiniteOrder factors r (u ++ v) ↔ hasFiniteOrder factors r (v ++ u) := by
  have h1 : PlainCong factors r (u ++ (v ++ u) ++ invWord factors r u) (u ++ v) := by
    have hc := PlainCong.ctx (u ++ v) [] (plainCong_invWord_right factors r u)
    simpa [List.append_assoc] using hc
  rw [← hasFiniteOrder_congr factors r h1, hasFiniteOrder_conj]

def isCyclicallyReduced (c : PWord factors r) : Prop :=
  isReduced factors r c ∧
  ∀ a b, c.head? = some a → c.getLast? = some b → notSameFactor factors r b a

theorem powList_nil {α : Type} : ∀ k : Nat, powList ([] : List α) k = [] := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [powList, ih]

theorem powList_length {α : Type} (c : List α) :
    ∀ k : Nat, (powList c k).length = k * c.length := by
  intro k
  induction k with
  | zero => simp [powList]
  | succ k ih =>
    simp [powList, ih, Nat.succ_mul, Nat.add_comm]

theorem powList_cyclicallyReduced {c : PWord factors r}
    (hc : isCyclicallyReduced factors r c) :
    ∀ k : Nat, 1 ≤ k →
      isReduced factors r (powList c k) ∧
      (powList c k).head? = c.head? ∧
      (powList c k).getLast? = c.getLast? := by
  intro k hk
  cases k with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      change isReduced factors r (c ++ []) ∧
        (c ++ []).head? = c.head? ∧ (c ++ []).getLast? = c.getLast?
      rw [List.append_nil]
      exact ⟨hc.1, rfl, rfl⟩
    | succ m ih =>
      obtain ⟨hred, hhead, hlast⟩ := ih (Nat.succ_le_succ (Nat.zero_le _))
      cases c with
      | nil =>
        rw [powList_nil]
        exact ⟨trivial, rfl, rfl⟩
      | cons x xs =>
        have hne_c : x :: xs ≠ [] := by simp
        have hne_p : powList (x :: xs) (m + 1) ≠ [] := by simp [powList]
        refine ⟨?_, ?_, ?_⟩
        · exact isReduced_append_join factors r hc.1 hred (fun a b ha hb => by
            rw [hhead] at hb
            exact hc.2 b a hb ha)
        · exact head?_append_of_ne_nil hne_c
        · change ((x :: xs) ++ powList (x :: xs) (m + 1)).getLast? = (x :: xs).getLast?
          rw [getLast?_append_of_ne_nil hne_p]
          exact hlast

theorem not_hasFiniteOrder_of_cyclicallyReduced {c : PWord factors r}
    (hc : isCyclicallyReduced factors r c) (hne : c ≠ []) :
    ¬ hasFiniteOrder factors r c := by
  rintro ⟨k, hk, hpow⟩
  have hred := (powList_cyclicallyReduced factors r hc k hk).1
  have hnf := plainCong_normForm factors r hpow
  rw [normForm_of_reduced factors r hred, normForm_of_reduced factors r (w := []) trivial] at hnf
  have hlen := congrArg List.length hnf
  rw [powList_length] at hlen
  have hclen : 1 ≤ c.length := by
    cases c with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp
  have hpos : 1 ≤ k * c.length := Nat.mul_le_mul hk hclen
  simp at hlen
  omega

theorem list_decomp_last {α : Type} :
    ∀ w : List α, w ≠ [] → ∃ pre b, w = pre ++ [b] := by
  intro w
  induction w with
  | nil => intro h; exact False.elim (h rfl)
  | cons a rest ih =>
    intro _
    cases rest with
    | nil => exact ⟨[], a, rfl⟩
    | cons b bs =>
      obtain ⟨pre, last, heq⟩ := ih (by simp)
      exact ⟨a :: pre, last, by simp [heq]⟩

theorem list_decomp_cons_last {α : Type} :
    ∀ w : List α, 2 ≤ w.length →
      ∃ a mid b, w = a :: mid ++ [b] := by
  intro w hw
  cases w with
  | nil => simp at hw
  | cons a rest =>
    have hne : rest ≠ [] := by
      intro h; subst h; simp at hw
    obtain ⟨mid, b, heq⟩ := list_decomp_last rest hne
    exact ⟨a, mid, b, by simp [heq]⟩

theorem finiteOrder_stem_aux :
    ∀ n : Nat, ∀ w : PWord factors r, w.length ≤ n →
      isReduced factors r w → w ≠ [] → hasFiniteOrder factors r w →
      ∃ u i x, x ≠ (factors[i]).one ∧ w = u ++ [.finElem i x] ++ invWord factors r u := by
  intro n
  induction n with
  | zero =>
    intro w hlen _ hne _
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro w hlen hred hne hfin
    by_cases hle1 : w.length ≤ 1
    · cases w with
      | nil => exact False.elim (hne rfl)
      | cons a rest =>
        cases rest with
        | nil =>
          cases a with
          | finElem i x =>
            exact ⟨[], i, x, hred, by simp [invWord]⟩
          | zGen j b =>
            have hcr : isCyclicallyReduced factors r [.zGen j b] := by
              refine ⟨trivial, fun x y hx hy => ?_⟩
              simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hx hy
              subst hx; subst hy
              intro ⟨_, hneg⟩
              cases b <;> simp at hneg
            exact False.elim (not_hasFiniteOrder_of_cyclicallyReduced factors r hcr (by simp) hfin)
        | cons _ _ => simp at hle1
    · have hge2 : 2 ≤ w.length := by omega
      obtain ⟨a, mid, b, hw⟩ := list_decomp_cons_last w hge2
      by_cases hns : notSameFactor factors r b a
      · have hcr : isCyclicallyReduced factors r w := by
          refine ⟨hred, fun x y hx hy => ?_⟩
          rw [hw] at hx hy
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hx
          have hgl : (a :: mid ++ [b]).getLast? = some b := by
            have := getLast?_append_of_ne_nil (u := a :: mid) (v := [b]) (by simp)
            simpa using this
          rw [hgl, Option.some.injEq] at hy
          subst hx; subst hy
          exact hns
        exact False.elim (not_hasFiniteOrder_of_cyclicallyReduced factors r hcr hne hfin)
      · have hred_w : isReduced factors r ([a] ++ mid ++ [b]) := by
          have : [a] ++ mid ++ [b] = w := by simpa [List.append_assoc] using hw.symm
          exact this ▸ hred
        have hred_mid : isReduced factors r mid :=
          isReduced_append_right factors r (u := [a]) (isReduced_append_left factors r hred_w)
        cases a with
        | zGen i ba =>
          cases b with
          | finElem _ _ => exact False.elim (hns trivial)
          | zGen j bb =>
            have hji : j = i ∧ bb = !ba := by
              by_cases h : j = i ∧ bb = !ba
              · exact h
              · exact False.elim (hns h)
            rcases hji with ⟨rfl, rfl⟩
            have hb_eq : PlainLetter.zGen j (!ba) = invLetter factors r (.zGen j ba) := rfl
            have hw_conj : w = [.zGen j ba] ++ mid ++ invWord factors r [.zGen j ba] := by
              simpa [invWord, hb_eq] using hw
            have hfin_mid : hasFiniteOrder factors r mid := by
              rw [hw_conj] at hfin
              exact (hasFiniteOrder_conj factors r [.zGen j ba] mid).mp hfin
            by_cases hmid_nil : mid = []
            · subst hmid_nil
              rw [hw] at hred
              have : notSameFactor factors r (.zGen j ba) (.zGen j (!ba)) := hred.2.1
              exact False.elim (this ⟨rfl, by cases ba <;> rfl⟩)
            · have hmid_len : mid.length ≤ n := by
                rw [hw] at hlen; simp at hlen; omega
              obtain ⟨u, k, x, hx, hmid_eq⟩ := ih mid hmid_len hred_mid hmid_nil hfin_mid
              refine ⟨.zGen j ba :: u, k, x, hx, ?_⟩
              rw [hw_conj, hmid_eq]
              simp [invWord, List.append_assoc]
        | finElem i xa =>
          cases b with
          | zGen _ _ => exact False.elim (hns trivial)
          | finElem j xb =>
            have hji : j = i := by
              by_cases h : j = i
              · exact h
              · exact False.elim (hns h)
            subst hji
            by_cases hinv : xb = (factors[j]).inv xa
            · subst hinv
              have hw_conj : w = [.finElem j xa] ++ mid ++ invWord factors r [.finElem j xa] := by
                simpa [invWord, invLetter] using hw
              have hfin_mid : hasFiniteOrder factors r mid := by
                rw [hw_conj] at hfin
                exact (hasFiniteOrder_conj factors r [.finElem j xa] mid).mp hfin
              by_cases hmid_nil : mid = []
              · subst hmid_nil
                rw [hw] at hred
                have : j ≠ j := hred.2.1
                exact False.elim (this rfl)
              · have hmid_len : mid.length ≤ n := by
                  rw [hw] at hlen; simp at hlen; omega
                obtain ⟨u, k, x, hx, hmid_eq⟩ := ih mid hmid_len hred_mid hmid_nil hfin_mid
                refine ⟨.finElem j xa :: u, k, x, hx, ?_⟩
                rw [hw_conj, hmid_eq]
                simp [invWord, List.append_assoc]
            · have hprod_ne : (factors[j]).mul xb xa ≠ (factors[j]).one := by
                intro h1
                have h2 := congrArg (fun z => (factors[j]).mul z ((factors[j]).inv xa)) h1
                rw [(factors[j]).mul_assoc, (factors[j]).mul_inv, (factors[j]).mul_one,
                    (factors[j]).one_mul] at h2
                exact hinv h2
              have hmid_ne : mid ≠ [] := by
                intro hnil
                subst hnil
                rw [hw] at hred
                exact hred.2.1 rfl
              let c : PWord factors r := .finElem j ((factors[j]).mul xb xa) :: mid
              have hred_c : isReduced factors r c := by
                have hred_am : isReduced factors r (.finElem j xa :: mid) :=
                  isReduced_append_left factors r (v := [.finElem j xb]) (by simpa [hw] using hred)
                exact isReduced_fin_replace factors r hprod_ne hred_am
              have hcr_c : isCyclicallyReduced factors r c := by
                refine ⟨hred_c, fun x y hx hy => ?_⟩
                simp only [c, List.head?_cons, Option.some.injEq] at hx
                subst hx
                have hgl_mid : mid.getLast? = some y := by
                  have := getLast?_append_of_ne_nil
                    (u := [PlainLetter.finElem j ((factors[j]).mul xb xa)])
                    (v := mid) hmid_ne
                  simpa [c] using this.symm.trans hy
                have hns_mb := isReduced_append_boundary factors r
                  (u := [PlainLetter.finElem j xa] ++ mid) (v := [.finElem j xb]) hred_w
                  (by rw [getLast?_append_of_ne_nil hmid_ne]; exact hgl_mid) rfl
                cases y with
                | finElem k _ => exact hns_mb
                | zGen _ _ => trivial
              have hswap :
                  hasFiniteOrder factors r ([.finElem j xb] ++ [.finElem j xa] ++ mid) := by
                have h1 :=
                  (hasFiniteOrder_swap factors r ([.finElem j xa] ++ mid) [.finElem j xb]).mp
                  (by simpa [hw, List.append_assoc] using hfin)
                simpa [List.append_assoc] using h1
              have hcong : PlainCong factors r ([.finElem j xb] ++ [.finElem j xa] ++ mid) c := by
                have hmul := PlainCong.ctx [] mid
                  (PlainCong.finMul (factors := factors) (r := r) j xb xa)
                simpa [c] using hmul
              have hfin_c : hasFiniteOrder factors r c :=
                (hasFiniteOrder_congr factors r hcong).mp hswap
              exact False.elim
                (not_hasFiniteOrder_of_cyclicallyReduced factors r hcr_c (by simp [c]) hfin_c)

theorem finiteOrder_stem {w : PWord factors r}
    (hred : isReduced factors r w) (hne : w ≠ []) (hfin : hasFiniteOrder factors r w) :
    ∃ u i x, x ≠ (factors[i]).one ∧ w = u ++ [.finElem i x] ++ invWord factors r u :=
  finiteOrder_stem_aux factors r w.length w (Nat.le_refl _) hred hne hfin

/-! 6.4: Transitivity of finite-order compatibility in plain groups -/

theorem notSameFactor_finElem_symm {i : Fin factors.length} {x y : Fin (factors[i]).card}
    {c : PLet factors r} (h : notSameFactor factors r (.finElem i x) c) :
    notSameFactor factors r (.finElem i y) c := by
  cases c with
  | finElem _ _ => exact h
  | zGen _ _ => trivial

theorem notSameFactor_finElem_right_symm {i : Fin factors.length} {x y : Fin (factors[i]).card}
    {c : PLet factors r} (h : notSameFactor factors r c (.finElem i x)) :
    notSameFactor factors r c (.finElem i y) := by
  cases c with
  | finElem _ _ => exact h
  | zGen _ _ => trivial

theorem conj_elem_ne_one (F : FinGroupFactor) (q x : Fin F.card) (hx : x ≠ F.one) :
    F.mul (F.inv q) (F.mul x q) ≠ F.one := by
  intro h
  have h1 := congrArg (F.mul q) h
  rw [← F.mul_assoc, F.mul_inv, F.one_mul, F.mul_one] at h1
  have h2 := congrArg (fun z => F.mul z (F.inv q)) h1
  rw [F.mul_assoc, F.mul_inv, F.mul_one] at h2
  exact hx h2

theorem mul_inv_ne_one (F : FinGroupFactor) (p q : Fin F.card) (hne : p ≠ q) :
    F.mul (F.inv p) q ≠ F.one := by
  intro h
  have h1 := congrArg (F.mul p) h
  rw [← F.mul_assoc, F.mul_inv, F.one_mul, F.mul_one] at h1
  exact hne h1.symm

theorem head_last_of_stem_cons {a : PLet factors r} {u' : PWord factors r}
    {i : Fin factors.length} {x : Fin (factors[i]).card} :
    ((a :: u') ++ [PlainLetter.finElem i x] ++ invWord factors r (a :: u')).head? = some a ∧
    ((a :: u') ++ [PlainLetter.finElem i x] ++ invWord factors r (a :: u')).getLast? =
      some (invLetter factors r a) := by
  constructor
  · rfl
  · simp only [invWord]
    rw [← List.append_assoc, getLast?_append_of_ne_nil (by simp)]
    rfl

theorem plain_same_stem_nil_cons {i j : Fin factors.length}
    {x : Fin (factors[i]).card} {y : Fin (factors[j]).card}
    {b : PLet factors r} {v' : PWord factors r}
    (hx : x ≠ (factors[i]).one)
    (hredV : isReduced factors r ((b :: v') ++ [.finElem j y] ++ invWord factors r (b :: v')))
    (hfin : hasFiniteOrder factors r
      ([.finElem i x] ++ ((b :: v') ++ [.finElem j y] ++ invWord factors r (b :: v')))) :
    False := by
  let V : PWord factors r := (b :: v') ++ [.finElem j y] ++ invWord factors r (b :: v')
  have hheadV : V.head? = some b := (head_last_of_stem_cons factors r).1
  have hlastV : V.getLast? = some (invLetter factors r b) := (head_last_of_stem_cons factors r).2
  by_cases hns : notSameFactor factors r (.finElem i x) b
  · have hns_rev : notSameFactor factors r (invLetter factors r b) (.finElem i x) := by
      cases b with
      | finElem k q => exact Ne.symm hns
      | zGen _ _ => trivial
    have hred_prod : isReduced factors r ([.finElem i x] ++ V) :=
      isReduced_append_join factors r hx hredV (fun c d hc hd => by
        simp only [List.getLast?_singleton, Option.some.injEq] at hc
        rw [hheadV, Option.some.injEq] at hd
        subst hc; subst hd
        exact hns)
    have hcr : isCyclicallyReduced factors r ([.finElem i x] ++ V) := by
      refine ⟨hred_prod, fun c d hc hd => ?_⟩
      simp only [List.cons_append, List.nil_append, List.head?_cons, Option.some.injEq] at hc
      subst hc
      have hneV : V ≠ [] := by simp [V]
      rw [getLast?_append_of_ne_nil hneV, hlastV, Option.some.injEq] at hd
      subst hd
      exact hns_rev
    exact not_hasFiniteOrder_of_cyclicallyReduced factors r hcr (by simp) hfin
  · cases b with
    | zGen _ _ => exact hns trivial
    | finElem k q =>
      have hik : i = k := by
        by_cases h : i = k
        · exact h
        · exact False.elim (hns h)
      subst hik
      let M : PWord factors r := v' ++ [.finElem j y] ++ invWord factors r v'
      have hV_eq : V = [.finElem i q] ++ M ++ [invLetter factors r (.finElem i q)] := by
        simp [V, M, invWord, List.append_assoc]
      have hredV' :
          isReduced factors r ([.finElem i q] ++ M ++ [invLetter factors r (.finElem i q)]) :=
        hV_eq ▸ hredV
      have hredM : isReduced factors r M :=
        isReduced_append_right factors r (u := [.finElem i q])
          (isReduced_append_left factors r hredV')
      have hneM : M ≠ [] := by
        intro hemp
        have hlen := congrArg List.length hemp
        simp [M] at hlen
      let x' : Fin (factors[i]).card := (factors[i]).mul ((factors[i]).inv q) ((factors[i]).mul x q)
      have hx' : x' ≠ (factors[i]).one := conj_elem_ne_one (factors[i]) q x hx
      have hred_c : isReduced factors r ([.finElem i x'] ++ M) := by
        refine isReduced_append_join factors r hx' hredM (fun c d hc hd => ?_)
        simp only [List.getLast?_singleton, Option.some.injEq] at hc
        subst hc
        have hqM := isReduced_append_boundary factors r (u := [.finElem i q]) (v := M)
          (isReduced_append_left factors r hredV') rfl hd
        exact notSameFactor_finElem_symm factors r hqM
      have hcr_c : isCyclicallyReduced factors r ([.finElem i x'] ++ M) := by
        refine ⟨hred_c, fun c d hc hd => ?_⟩
        simp only [List.cons_append, List.nil_append, List.head?_cons, Option.some.injEq] at hc
        subst hc
        rw [getLast?_append_of_ne_nil hneM] at hd
        have hMq := isReduced_append_boundary factors r
          (u := [.finElem i q] ++ M) (v := [invLetter factors r (.finElem i q)]) hredV'
          (by rw [getLast?_append_of_ne_nil hneM]; exact hd) rfl
        exact notSameFactor_finElem_right_symm factors r hMq
      have hfin_conj : hasFiniteOrder factors r
          ([invLetter factors r (.finElem i q)] ++ ([.finElem i x] ++ V) ++ [.finElem i q]) := by
        have := (hasFiniteOrder_conj factors r [invLetter factors r (.finElem i q)]
          ([.finElem i x] ++ V)).mpr hfin
        simpa [invWord, invLetter_invLetter] using this
      have hcong_left : PlainCong factors r
          ([invLetter factors r (.finElem i q), .finElem i x, .finElem i q])
          [.finElem i x'] := by
        have h1 := PlainCong.ctx [invLetter factors r (.finElem i q)] []
          (PlainCong.finMul (factors := factors) (r := r) i x q)
        simp only [List.cons_append, List.nil_append, List.append_nil] at h1
        have h2 := PlainCong.finMul (factors := factors) (r := r) i ((factors[i]).inv q)
          ((factors[i]).mul x q)
        exact PlainCong.trans h1 h2
      have hcong_right : PlainCong factors r
          ([invLetter factors r (.finElem i q), .finElem i q]) [] :=
        plainCong_invLetter_left factors r (.finElem i q)
      have hcong_all : PlainCong factors r
          ([invLetter factors r (.finElem i q)] ++ ([.finElem i x] ++ V) ++ [.finElem i q])
          ([.finElem i x'] ++ M) := by
        have heq_in :
            [invLetter factors r (.finElem i q)] ++ ([.finElem i x] ++ V) ++ [.finElem i q] =
            ([invLetter factors r (.finElem i q), .finElem i x, .finElem i q] ++ M) ++
            [invLetter factors r (.finElem i q), .finElem i q] := by
          rw [hV_eq]
          simp [List.append_assoc]
        rw [heq_in]
        have ha := plainCong_append factors r hcong_left (PlainCong.refl M)
        have hb := plainCong_append factors r ha hcong_right
        simpa using hb
      have hfin_c : hasFiniteOrder factors r ([.finElem i x'] ++ M) :=
        (hasFiniteOrder_congr factors r hcong_all).mp hfin_conj
      exact not_hasFiniteOrder_of_cyclicallyReduced factors r hcr_c (by simp) hfin_c

theorem plain_same_stem :
    ∀ u v : PWord factors r,
      ∀ (i j : Fin factors.length) (x : Fin (factors[i]).card) (y : Fin (factors[j]).card),
        x ≠ (factors[i]).one → y ≠ (factors[j]).one →
        isReduced factors r (u ++ [.finElem i x] ++ invWord factors r u) →
        isReduced factors r (v ++ [.finElem j y] ++ invWord factors r v) →
        hasFiniteOrder factors r
          ((u ++ [.finElem i x] ++ invWord factors r u) ++
           (v ++ [.finElem j y] ++ invWord factors r v)) →
        u = v ∧ i = j := by
  intro u
  induction u with
  | nil =>
    intro v i j x y hx hy hredU hredV hfin
    cases v with
    | nil =>
      refine ⟨rfl, ?_⟩
      by_cases hij : i = j
      · exact hij
      · have hcr : isCyclicallyReduced factors r [.finElem i x, .finElem j y] := by
          refine ⟨⟨hx, hij, hy⟩, fun c d hc hd => ?_⟩
          simp only [List.head?_cons, Option.some.injEq] at hc
          have hgl :
              ([PlainLetter.finElem i x, PlainLetter.finElem j y] : PWord factors r).getLast? =
              some (.finElem j y) := rfl
          rw [hgl, Option.some.injEq] at hd
          subst hc; subst hd
          exact Ne.symm hij
        have hfin2 : hasFiniteOrder factors r [.finElem i x, .finElem j y] := by
          simpa [invWord] using hfin
        exact False.elim (not_hasFiniteOrder_of_cyclicallyReduced factors r hcr (by simp) hfin2)
    | cons b v' =>
      exact False.elim (plain_same_stem_nil_cons factors r hx hredV (by simpa [invWord] using hfin))
  | cons a u' ih =>
    intro v i j x y hx hy hredU hredV hfin
    cases v with
    | nil =>
      have hswap := (hasFiniteOrder_swap factors r
        ((a :: u') ++ [.finElem i x] ++ invWord factors r (a :: u'))
        ([.finElem j y])).mp (by simpa [invWord] using hfin)
      exact False.elim (plain_same_stem_nil_cons factors r hy hredU hswap)
    | cons b v' =>
      let U : PWord factors r := (a :: u') ++ [.finElem i x] ++ invWord factors r (a :: u')
      let V : PWord factors r := (b :: v') ++ [.finElem j y] ++ invWord factors r (b :: v')
      let M1 : PWord factors r := u' ++ [.finElem i x] ++ invWord factors r u'
      let M2 : PWord factors r := v' ++ [.finElem j y] ++ invWord factors r v'
      have hU_eq : U = [a] ++ M1 ++ [invLetter factors r a] := by
        simp [U, M1, invWord, List.append_assoc]
      have hV_eq : V = [b] ++ M2 ++ [invLetter factors r b] := by
        simp [V, M2, invWord, List.append_assoc]
      have hredU' : isReduced factors r ([a] ++ M1 ++ [invLetter factors r a]) := hU_eq ▸ hredU
      have hredV' : isReduced factors r ([b] ++ M2 ++ [invLetter factors r b]) := hV_eq ▸ hredV
      by_cases hab : a = b
      · subst hab
        have hredM1 : isReduced factors r M1 :=
          isReduced_append_right factors r (u := [a]) (isReduced_append_left factors r hredU')
        have hredM2 : isReduced factors r M2 :=
          isReduced_append_right factors r (u := [a]) (isReduced_append_left factors r hredV')
        have hcong : PlainCong factors r ([a] ++ (M1 ++ M2) ++ invWord factors r [a]) (U ++ V) := by
          have hc := PlainCong.ctx ([a] ++ M1) (M2 ++ [invLetter factors r a])
            (PlainCong.symm (plainCong_invLetter_left factors r a))
          have hl : ([a] ++ M1) ++ [] ++ (M2 ++ [invLetter factors r a]) =
              [a] ++ (M1 ++ M2) ++ invWord factors r [a] := by
            simp [invWord, List.append_assoc]
          have hr : ([a] ++ M1) ++ [invLetter factors r a, a] ++ (M2 ++ [invLetter factors r a]) =
              U ++ V := by
            rw [hU_eq, hV_eq]
            simp [List.append_assoc]
          rw [hl, hr] at hc
          exact hc
        have hfinM : hasFiniteOrder factors r (M1 ++ M2) := by
          have h1 := (hasFiniteOrder_congr factors r hcong).mpr hfin
          exact (hasFiniteOrder_conj factors r [a] (M1 ++ M2)).mp h1
        obtain ⟨hu', hij⟩ := ih v' i j x y hx hy hredM1 hredM2 hfinM
        exact ⟨congrArg (List.cons a) hu', hij⟩
      · by_cases hns : notSameFactor factors r (invLetter factors r a) b
        · have hns_rev : notSameFactor factors r (invLetter factors r b) a := by
            have := notSameFactor_invLetter factors r hns
            rwa [invLetter_invLetter] at this
          have hheadU : U.head? = some a := (head_last_of_stem_cons factors r).1
          have hlastU : U.getLast? = some (invLetter factors r a) :=
            (head_last_of_stem_cons factors r).2
          have hheadV : V.head? = some b := (head_last_of_stem_cons factors r).1
          have hlastV : V.getLast? = some (invLetter factors r b) :=
            (head_last_of_stem_cons factors r).2
          have hred_UV : isReduced factors r (U ++ V) :=
            isReduced_append_join factors r hredU hredV (fun c d hc hd => by
              rw [hlastU, Option.some.injEq] at hc
              rw [hheadV, Option.some.injEq] at hd
              subst hc; subst hd
              exact hns)
          have hcr_UV : isCyclicallyReduced factors r (U ++ V) := by
            refine ⟨hred_UV, fun c d hc hd => ?_⟩
            have hneU : U ≠ [] := by simp [U]
            have hneV : V ≠ [] := by simp [V]
            rw [head?_append_of_ne_nil hneU, hheadU, Option.some.injEq] at hc
            rw [getLast?_append_of_ne_nil hneV, hlastV, Option.some.injEq] at hd
            subst hc; subst hd
            exact hns_rev
          exact False.elim
            (not_hasFiniteOrder_of_cyclicallyReduced factors r hcr_UV (by simp [U]) hfin)
        · cases a with
          | zGen ka sa =>
            cases b with
            | finElem _ _ => exact False.elim (hns trivial)
            | zGen kb sb =>
              have hcond : ka = kb ∧ (!sa) = !sb := by
                by_cases h : ka = kb ∧ (!sa) = !sb
                · exact h
                · exact False.elim (hns h)
              rcases hcond with ⟨rfl, hss⟩
              have hsb : sa = sb := by cases sa <;> cases sb <;> simp_all
              subst hsb
              exact False.elim (hab rfl)
          | finElem ka p =>
            cases b with
            | zGen _ _ => exact False.elim (hns trivial)
            | finElem kb q =>
              have hkk : ka = kb := by
                by_cases h : ka = kb
                · exact h
                · exact False.elim (hns h)
              subst hkk
              have hpq : p ≠ q := fun hp => hab (by subst hp; rfl)
              let d : Fin (factors[ka]).card := (factors[ka]).mul ((factors[ka]).inv q) p
              let c : Fin (factors[ka]).card := (factors[ka]).mul ((factors[ka]).inv p) q
              have hd_ne : d ≠ (factors[ka]).one := mul_inv_ne_one (factors[ka]) q p (Ne.symm hpq)
              have hc_ne : c ≠ (factors[ka]).one := mul_inv_ne_one (factors[ka]) p q hpq
              have hredM1 : isReduced factors r M1 :=
                isReduced_append_right factors r (u := [.finElem ka p])
                  (isReduced_append_left factors r hredU')
              have hredM2 : isReduced factors r M2 :=
                isReduced_append_right factors r (u := [.finElem ka q])
                  (isReduced_append_left factors r hredV')
              have hneM1 : M1 ≠ [] := by
                intro hemp; have := congrArg List.length hemp; simp [M1] at this
              have hneM2 : M2 ≠ [] := by
                intro hemp; have := congrArg List.length hemp; simp [M2] at this
              let W1 : PWord factors r := [.finElem ka d] ++ M1
              let W2 : PWord factors r := [.finElem ka c] ++ M2
              have hredW1 : isReduced factors r W1 :=
                isReduced_append_join factors r hd_ne hredM1 (fun l1 l2 hl1 hl2 => by
                  simp only [List.getLast?_singleton, Option.some.injEq] at hl1
                  subst hl1
                  exact notSameFactor_finElem_symm factors r
                    (isReduced_append_boundary factors r (u := [.finElem ka p]) (v := M1)
                      (isReduced_append_left factors r hredU') rfl hl2))
              have hredW2 : isReduced factors r W2 :=
                isReduced_append_join factors r hc_ne hredM2 (fun l1 l2 hl1 hl2 => by
                  simp only [List.getLast?_singleton, Option.some.injEq] at hl1
                  subst hl1
                  exact notSameFactor_finElem_symm factors r
                    (isReduced_append_boundary factors r (u := [.finElem ka q]) (v := M2)
                      (isReduced_append_left factors r hredV') rfl hl2))
              have hredW : isReduced factors r (W1 ++ W2) :=
                isReduced_append_join factors r hredW1 hredW2 (fun l1 l2 hl1 hl2 => by
                  rw [getLast?_append_of_ne_nil hneM1] at hl1
                  simp only [W2, List.cons_append, List.nil_append, List.head?_cons,
                    Option.some.injEq] at hl2
                  subst hl2
                  exact notSameFactor_finElem_right_symm factors r
                    (isReduced_append_boundary factors r
                      (u := [.finElem ka p] ++ M1)
                      (v := [invLetter factors r (.finElem ka p)]) hredU'
                      (by rw [getLast?_append_of_ne_nil hneM1]; exact hl1) rfl))
              have hcrW : isCyclicallyReduced factors r (W1 ++ W2) := by
                refine ⟨hredW, fun l1 l2 hl1 hl2 => ?_⟩
                simp only [W1, List.cons_append, List.nil_append, List.head?_cons,
                  Option.some.injEq] at hl1
                subst hl1
                have hneW2 : W2 ≠ [] := by simp [W2]
                rw [getLast?_append_of_ne_nil hneW2, getLast?_append_of_ne_nil hneM2] at hl2
                exact notSameFactor_finElem_right_symm factors r
                  (isReduced_append_boundary factors r
                    (u := [.finElem ka q] ++ M2) (v := [invLetter factors r (.finElem ka q)]) hredV'
                    (by rw [getLast?_append_of_ne_nil hneM2]; exact hl2) rfl)
              have hfin_conj : hasFiniteOrder factors r
                  ([invLetter factors r (.finElem ka q)] ++ (U ++ V) ++ [.finElem ka q]) := by
                have := (hasFiniteOrder_conj factors r
                  [invLetter factors r (.finElem ka q)] (U ++ V)).mpr hfin
                simpa [invWord, invLetter_invLetter] using this
              have hcong1 : PlainCong factors r
                  [invLetter factors r (.finElem ka q), .finElem ka p] [.finElem ka d] :=
                PlainCong.finMul ka ((factors[ka]).inv q) p
              have hcong2 : PlainCong factors r
                  [invLetter factors r (.finElem ka p), .finElem ka q] [.finElem ka c] :=
                PlainCong.finMul ka ((factors[ka]).inv p) q
              have hcong3 : PlainCong factors r
                  [invLetter factors r (.finElem ka q), .finElem ka q] [] :=
                plainCong_invLetter_left factors r (.finElem ka q)
              have hcong_all : PlainCong factors r
                  ([invLetter factors r (.finElem ka q)] ++ (U ++ V) ++ [.finElem ka q])
                  (W1 ++ W2) := by
                have heq_in : [invLetter factors r (.finElem ka q)] ++ (U ++ V) ++ [.finElem ka q] =
                    [invLetter factors r (.finElem ka q), .finElem ka p] ++ M1 ++
                    [invLetter factors r (.finElem ka p), .finElem ka q] ++ M2 ++
                    [invLetter factors r (.finElem ka q), .finElem ka q] := by
                  rw [hU_eq, hV_eq]
                  simp [List.append_assoc]
                rw [heq_in]
                have hA := plainCong_append factors r hcong1 (PlainCong.refl M1)
                have hB := plainCong_append factors r hA hcong2
                have hC := plainCong_append factors r hB (PlainCong.refl M2)
                have hD := plainCong_append factors r hC hcong3
                simpa [W1, W2, List.append_assoc] using hD
              have hfinW : hasFiniteOrder factors r (W1 ++ W2) :=
                (hasFiniteOrder_congr factors r hcong_all).mp hfin_conj
              exact False.elim
                (not_hasFiniteOrder_of_cyclicallyReduced factors r hcrW (by simp [W1]) hfinW)

theorem plain_finiteOrder_trans {a b c : PWord factors r}
    (ha_ne : ¬ PlainCong factors r a [])
    (hb_ne : ¬ PlainCong factors r b [])
    (hc_ne : ¬ PlainCong factors r c [])
    (ha_fin : hasFiniteOrder factors r a)
    (hb_fin : hasFiniteOrder factors r b)
    (hc_fin : hasFiniteOrder factors r c)
    (hab_fin : hasFiniteOrder factors r (a ++ b))
    (hbc_fin : hasFiniteOrder factors r (b ++ c)) :
    hasFiniteOrder factors r (a ++ c) := by
  let a0 := normForm factors r a
  let b0 := normForm factors r b
  let c0 := normForm factors r c
  have ha_eq : PlainCong factors r a a0 := plainCong_to_normForm factors r a
  have hb_eq : PlainCong factors r b b0 := plainCong_to_normForm factors r b
  have hc_eq : PlainCong factors r c c0 := plainCong_to_normForm factors r c
  have ha0_ne : a0 ≠ [] := fun h => ha_ne (h ▸ ha_eq)
  have hb0_ne : b0 ≠ [] := fun h => hb_ne (h ▸ hb_eq)
  have hc0_ne : c0 ≠ [] := fun h => hc_ne (h ▸ hc_eq)
  obtain ⟨u, i, x, hx, ha0_form⟩ := finiteOrder_stem factors r
    (normForm_reduced factors r a) ha0_ne ((hasFiniteOrder_congr factors r ha_eq).mp ha_fin)
  obtain ⟨v, j, y, hy, hb0_form⟩ := finiteOrder_stem factors r
    (normForm_reduced factors r b) hb0_ne ((hasFiniteOrder_congr factors r hb_eq).mp hb_fin)
  obtain ⟨w, k, z, hz, hc0_form⟩ := finiteOrder_stem factors r
    (normForm_reduced factors r c) hc0_ne ((hasFiniteOrder_congr factors r hc_eq).mp hc_fin)
  have hab0_fin : hasFiniteOrder factors r (a0 ++ b0) :=
    (hasFiniteOrder_congr factors r (plainCong_append factors r ha_eq hb_eq)).mp hab_fin
  have hbc0_fin : hasFiniteOrder factors r (b0 ++ c0) :=
    (hasFiniteOrder_congr factors r (plainCong_append factors r hb_eq hc_eq)).mp hbc_fin
  have hredA0 : isReduced factors r (u ++ [.finElem i x] ++ invWord factors r u) :=
    ha0_form ▸ normForm_reduced factors r a
  have hredB0 : isReduced factors r (v ++ [.finElem j y] ++ invWord factors r v) :=
    hb0_form ▸ normForm_reduced factors r b
  have hredC0 : isReduced factors r (w ++ [.finElem k z] ++ invWord factors r w) :=
    hc0_form ▸ normForm_reduced factors r c
  obtain ⟨huv, hij⟩ := plain_same_stem factors r u v i j x y hx hy hredA0 hredB0
    (ha0_form ▸ hb0_form ▸ hab0_fin)
  obtain ⟨hvw, hjk⟩ := plain_same_stem factors r v w j k y z hy hz hredB0 hredC0
    (hb0_form ▸ hc0_form ▸ hbc0_fin)
  subst huv; subst hvw; subst hij; subst hjk
  have hac_cong : PlainCong factors r (a0 ++ c0)
      (u ++ [.finElem i ((factors[i]).mul x z)] ++ invWord factors r u) := by
    change PlainCong factors r (normForm factors r a ++ normForm factors r c) _
    rw [ha0_form, hc0_form]
    have h1 := PlainCong.ctx (u ++ [.finElem i x]) ([.finElem i z] ++ invWord factors r u)
      (plainCong_invWord_left factors r u)
    have h2 := PlainCong.ctx u (invWord factors r u)
      (PlainCong.finMul (factors := factors) (r := r) i x z)
    have hl1 : (u ++ [.finElem i x]) ++ (invWord factors r u ++ u) ++
          ([.finElem i z] ++ invWord factors r u) =
        (u ++ [.finElem i x] ++ invWord factors r u) ++
          (u ++ [.finElem i z] ++ invWord factors r u) := by
      simp [List.append_assoc]
    have hr1 : (u ++ [.finElem i x]) ++ [] ++ ([.finElem i z] ++ invWord factors r u) =
        u ++ [.finElem i x, .finElem i z] ++ invWord factors r u := by
      simp [List.append_assoc]
    rw [hl1, hr1] at h1
    exact PlainCong.trans h1 h2
  obtain ⟨m, hm, hpow_one⟩ := finGroup_has_order (factors[i]) ((factors[i]).mul x z)
  have hfin_elem : hasFiniteOrder factors r [.finElem i ((factors[i]).mul x z)] := by
    refine ⟨m, hm, ?_⟩
    have hpow_lem : ∀ t : Nat, ∀ e : Fin (factors[i]).card,
        PlainCong factors r (powList [.finElem i e] t) [.finElem i (finPow (factors[i]) e t)] := by
      intro t
      induction t with
      | zero =>
        intro e
        exact PlainCong.symm (PlainCong.finOne i)
      | succ t iht =>
        intro e
        simp only [powList, finPow]
        have h1 := plainCong_append factors r (PlainCong.refl [.finElem i e]) (iht e)
        exact PlainCong.trans h1 (PlainCong.finMul i e (finPow (factors[i]) e t))
    have h1 := hpow_lem m ((factors[i]).mul x z)
    rw [hpow_one] at h1
    exact PlainCong.trans h1 (PlainCong.finOne i)
  have hfin_conj :=
    (hasFiniteOrder_conj factors r u [.finElem i ((factors[i]).mul x z)]).mpr hfin_elem
  have hfin_ac0 := (hasFiniteOrder_congr factors r hac_cong).mpr hfin_conj
  exact (hasFiniteOrder_congr factors r (plainCong_append factors r ha_eq hc_eq)).mpr hfin_ac0

end PlainGroupTheory

/-! Part 7: Final refutation of `OpenProblem` -/

theorem hom_powList {factors : List FinGroupFactor} {r : Nat}
    (f : Word → PWord factors r)
    (hf_nil : PlainCong factors r (f []) [])
    (hf_mul : ∀ u v, PlainCong factors r (f (u ++ v)) (f u ++ f v))
    (u : Word) : ∀ k : Nat, PlainCong factors r (f (powList u k)) (powList (f u) k) := by
  intro k
  induction k with
  | zero => exact hf_nil
  | succ k ih =>
    simp only [powList]
    exact PlainCong.trans (hf_mul u (powList u k))
      (plainCong_append factors r (PlainCong.refl (f u)) ih)

theorem counterSRS_not_plain : ¬ isPlainGroup counterSRS := by
  rintro ⟨factors, r, f, g, hf_cong, hf_nil, hf_mul, hg_cong, hg_nil, _, hgf, _⟩
  have map_ne_nil : ∀ u : Word, ¬ ThueCong counterSRS u [] → ¬ PlainCong factors r (f u) [] := by
    intro u hu hfu
    have h1 := hg_cong (f u) [] hfu
    have h2 := ThueCong.trans (ThueCong.symm (hgf u)) (ThueCong.trans h1 hg_nil)
    exact hu h2
  have map_fin : ∀ u : Word, ∀ k : Nat, 1 ≤ k → ThueCong counterSRS (powList u k) [] →
      hasFiniteOrder factors r (f u) := by
    intro u k hk hpow
    refine ⟨k, hk, ?_⟩
    have h1 := PlainCong.symm (hom_powList f hf_nil hf_mul u k)
    have h2 := hf_cong (powList u k) [] hpow
    exact PlainCong.trans h1 (PlainCong.trans h2 hf_nil)
  have hR_ne := map_ne_nil wR not_thueCong_wR_nil
  have hS_ne := map_ne_nil wS not_thueCong_wS_nil
  have hT_ne := map_ne_nil wT not_thueCong_wT_nil
  have hR_fin := map_fin wR 3 (by decide) wR_pow3
  have hS_fin := map_fin wS 2 (by decide) wS_pow2
  have hT_fin := map_fin wT 3 (by decide) wT_pow3
  have hRS_fin : hasFiniteOrder factors r (f wR ++ f wS) :=
    (hasFiniteOrder_congr factors r (hf_mul wR wS)).mp (map_fin (wR ++ wS) 2 (by decide) wRS_pow2)
  have hST_fin : hasFiniteOrder factors r (f wS ++ f wT) :=
    (hasFiniteOrder_congr factors r (hf_mul wS wT)).mp (map_fin (wS ++ wT) 2 (by decide) wST_pow2)
  have hRT_fin : hasFiniteOrder factors r (f wR ++ f wT) :=
    plain_finiteOrder_trans factors r hR_ne hS_ne hT_ne hR_fin hS_fin hT_fin hRS_fin hST_fin
  have hRT_fin_f : hasFiniteOrder factors r (f (wR ++ wT)) :=
    (hasFiniteOrder_congr factors r (hf_mul wR wT)).mpr hRT_fin
  rcases hRT_fin_f with ⟨k, hk, hpow_f⟩
  have h1 := PlainCong.trans (hom_powList f hf_nil hf_mul (wR ++ wT) k) hpow_f
  have h2 := hg_cong (f (powList (wR ++ wT) k)) [] h1
  have h3 := ThueCong.trans (ThueCong.symm (hgf (powList (wR ++ wT) k))) (ThueCong.trans h2 hg_nil)
  exact not_thueCong_wRT_pow_nil k hk h3

theorem refutation : ¬ OpenProblem := by
  intro hOpen
  exact counterSRS_not_plain
    (hOpen counterSRS counterSRS_isLengthReducing counterSRS_isConfluent counterSRS_presentsGroup)

end MadlenerOttoCounterexample

theorem BR.solution :
    ¬ (Boundless.Curated.CS_F_LOG_0015.OpenProblem) :=
  MadlenerOttoCounterexample.refutation

theorem BR.disproof :
    ¬ (Boundless.Curated.CS_F_LOG_0015.OpenProblem) :=
  MadlenerOttoCounterexample.refutation
