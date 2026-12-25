import Boundless.Problems.Curated.CsDLang0151IsEveryFixedPointCombinatorInThePureL

/-!
Proof of CS-D-LANG-0148 (Joseph Helfer's conjecture):
Every fixed-point combinator in the pure untyped lambda-calculus is a least
fixed-point combinator with respect to the operational beta-normal-form preorder.

Proof architecture (pure Lean 4 core, zero external library dependencies):
1. De Bruijn shifting/substitution algebra and Church-Rosser for pure beta-reduction
   via Takahashi parallel reduction and complete development.
2. Wadsworth numeric-indexed lambda-calculus (ITerm) with outer cap indices,
   providing Strong Normalization (via a Kripke-monotone indexed reducibility
   predicate Comp) and Confluence (via Local Confluence and Newman's Lemma).
3. Lifting of finite beta-reductions to indexed reductions, syntactic bot-preorder
   LeO, direct approximants omega(W), and the Approximation Theorem: if T F N
   beta-reduces to a normal form nf, then some beta-reduct W of T has an approximant
   A <=_O omega(W) such that any pure term P >=_O A satisfies P F N ->>_beta nf.
4. For any fixed-point combinator T and beta-reduct W of T, Church-Rosser on
   W x =_beta x (W x) forces omega(W) <=_O lam (x^k bot) for some k.
   Taking P = lam (x^k M) for any M with F M =_beta M (and x not free in M) yields
   P F N ->>_beta nf and P F N =_beta F^k M N =_beta M N, hence HasBetaNF (M N) nf.

Scope: beta-equivalence and beta-normal forms, as in the curated `Goal`. The paper also
states the preorder for beta-eta, which is not treated here. `fpc_least_all_terms` proves
the beta statement for all terms F, M and all test arguments N, closed or not, as in
Definition 2 of the paper; `Goal` is its special case for closed terms.
-/

namespace FixedPointCombinatorLeastProof

open Boundless.Problems.Curated.EveryFixedPointCombinatorLeast

/-! Part 1: De Bruijn algebra and basic beta-reduction closure -/

theorem shiftUp_zero (c : Nat) (t : Term) : shiftUp 0 c t = t := by
  induction t generalizing c with
  | var n =>
    simp only [shiftUp]
    split <;> simp
  | app t u iht ihu => simp only [shiftUp, iht, ihu]
  | abs b ihb => simp only [shiftUp, ihb]

theorem shiftUp_add (d1 d2 c c' : Nat) (hlo : c ≤ c') (hhi : c' ≤ c + d2) (t : Term) :
    shiftUp d1 c' (shiftUp d2 c t) = shiftUp (d1 + d2) c t := by
  induction t generalizing c c' with
  | var n =>
    simp only [shiftUp]
    by_cases h1 : n < c
    · have h2 : n < c' := by omega
      simp [shiftUp, h1, h2]
    · have h2 : ¬ (n + d2 < c') := by omega
      simp only [h1, ↓reduceIte, shiftUp, h2]
      congr 1; omega
  | app t u iht ihu => simp only [shiftUp, iht c c' hlo hhi, ihu c c' hlo hhi]
  | abs b ihb =>
    simp only [shiftUp]
    rw [ihb (c + 1) (c' + 1) (by omega) (by omega)]

theorem shiftUp_comm (d1 d2 c1 c2 : Nat) (h : c1 ≤ c2) (t : Term) :
    shiftUp d1 c1 (shiftUp d2 c2 t) = shiftUp d2 (c2 + d1) (shiftUp d1 c1 t) := by
  induction t generalizing c1 c2 with
  | var n =>
    by_cases h1 : n < c1
    · have h2 : n < c2 := by omega
      have h3 : n < c2 + d1 := by omega
      simp [shiftUp, h1, h2, h3]
    · by_cases h2 : n < c2
      · have h3 : n + d1 < c2 + d1 := by omega
        simp [shiftUp, h1, h2, h3]
      · have h3 : ¬ (n + d2 < c1) := by omega
        have h4 : ¬ (n + d1 < c2 + d1) := by omega
        simp only [shiftUp, h1, h2, h3, h4, ↓reduceIte]
        congr 1; omega
  | app t u iht ihu => simp only [shiftUp, iht c1 c2 h, ihu c1 c2 h]
  | abs b ihb =>
    simp only [shiftUp]
    have h1 := ihb (c1 + 1) (c2 + 1) (by omega)
    have h2 : c2 + 1 + d1 = c2 + d1 + 1 := by omega
    rw [h2] at h1
    rw [h1]

theorem shiftUp_noFreeAbove (d c k : Nat) (hck : k ≤ c) (t : Term) (ht : NoFreeAbove k t) :
    shiftUp d c t = t := by
  induction t generalizing c k with
  | var n =>
    simp only [NoFreeAbove] at ht
    simp only [shiftUp]
    have hlt : n < c := by omega
    simp [hlt]
  | app t u iht ihu =>
    simp only [NoFreeAbove] at ht
    simp only [shiftUp, iht c k hck ht.1, ihu c k hck ht.2]
  | abs b ihb =>
    simp only [NoFreeAbove] at ht
    simp only [shiftUp, ihb (c + 1) (k + 1) (by omega) ht]

theorem shiftUp_subst_ge (d c j : Nat) (h : j ≤ c) (s t : Term) :
    shiftUp d c (subst j s t) = subst j (shiftUp d (c - j) s) (shiftUp d (c + 1) t) := by
  induction t generalizing c j with
  | var n =>
    by_cases h1 : n < j
    · have h2 : n < c := by omega
      have h3 : n < c + 1 := by omega
      simp [subst, shiftUp, h1, h2, h3]
    · by_cases h2 : n = j
      · subst h2
        have h3 : n < c + 1 := by omega
        simp only [subst, shiftUp, Nat.lt_irrefl, ↓reduceIte, h3]
        have hcomm2 := shiftUp_comm n d 0 (c - n) (Nat.zero_le _) s
        have hsum2 : c - n + n = c := by omega
        rw [hsum2] at hcomm2
        exact hcomm2.symm
      · by_cases h3 : n < c + 1
        · have h4 : n - 1 < c := by omega
          simp [subst, shiftUp, h1, h2, h3, h4]
        · have h4 : ¬ (n - 1 < c) := by omega
          have h5 : ¬ (n + d < j) := by omega
          have h6 : ¬ (n + d = j) := by omega
          simp only [subst, shiftUp, h1, h2, h3, h4, h5, h6, ↓reduceIte]
          congr 1; omega
  | app t u iht ihu => simp only [subst, shiftUp, iht c j h, ihu c j h]
  | abs b ihb =>
    simp only [subst, shiftUp]
    have hsub : c + 1 - (j + 1) = c - j := by omega
    have hb := ihb (c + 1) (j + 1) (by omega)
    rw [hsub] at hb
    rw [hb]

theorem shiftUp_subst_le (d c j : Nat) (h : c ≤ j) (s t : Term) :
    shiftUp d c (subst j s t) = subst (j + d) s (shiftUp d c t) := by
  induction t generalizing c j with
  | var n =>
    by_cases h1 : n < c
    · have h2 : n < j := by omega
      have h3 : n < j + d := by omega
      simp [subst, shiftUp, h1, h2, h3]
    · by_cases h2 : n < j
      · have h3 : n + d < j + d := by omega
        simp [subst, shiftUp, h1, h2, h3]
      · by_cases h3 : n = j
        · subst h3
          simp only [subst, shiftUp, h1, Nat.lt_irrefl, ↓reduceIte]
          have hadd := shiftUp_add d n 0 c (Nat.zero_le _) (by omega) s
          have hsum : d + n = n + d := Nat.add_comm d n
          rw [hsum] at hadd
          exact hadd
        · have h4 : ¬ (n - 1 < c) := by omega
          have h5 : ¬ (n + d < j + d) := by omega
          have h6 : ¬ (n + d = j + d) := by omega
          simp only [subst, shiftUp, h1, h2, h3, h4, h5, h6, ↓reduceIte]
          congr 1; omega
  | app t u iht ihu => simp only [subst, shiftUp, iht c j h, ihu c j h]
  | abs b ihb =>
    simp only [subst, shiftUp]
    have hb := ihb (c + 1) (j + 1) (by omega)
    have heq : j + 1 + d = j + d + 1 := by omega
    rw [heq] at hb
    rw [hb]

theorem subst_shiftUp_cancel (j d c : Nat) (hlo : c ≤ j) (hhi : j < c + d) (s t : Term) :
    subst j s (shiftUp d c t) = shiftUp (d - 1) c t := by
  induction t generalizing j c with
  | var n =>
    by_cases h1 : n < c
    · have h2 : n < j := by omega
      simp [shiftUp, subst, h1, h2]
    · have h2 : ¬ (n + d < j) := by omega
      have h3 : ¬ (n + d = j) := by omega
      simp only [shiftUp, subst, h1, h2, h3, ↓reduceIte]
      congr 1; omega
  | app t u iht ihu => simp only [shiftUp, subst, iht j c hlo hhi, ihu j c hlo hhi]
  | abs b ihb =>
    simp only [shiftUp, subst]
    rw [ihb (j + 1) (c + 1) (by omega) (by omega)]

theorem subst_shiftUp_ge (j d c : Nat) (h : c + d ≤ j) (s t : Term) :
    subst j s (shiftUp d c t) = shiftUp d c (subst (j - d) s t) := by
  induction t generalizing j c with
  | var n =>
    by_cases h1 : n < c
    · have h2 : n < j := by omega
      have h3 : n < j - d := by omega
      simp [shiftUp, subst, h1, h2, h3]
    · by_cases h2 : n < j - d
      · have h3 : n + d < j := by omega
        simp [shiftUp, subst, h1, h2, h3]
      · by_cases h3 : n = j - d
        · subst h3
          have h1' : ¬ (j - d < c) := by omega
          have h4 : j - d + d = j := by omega
          simp only [shiftUp, subst, h1', h4, Nat.lt_irrefl, ↓reduceIte]
          have hadd := shiftUp_add d (j - d) 0 c (Nat.zero_le _) (by omega) s
          have heq : d + (j - d) = j := by omega
          rw [heq] at hadd
          exact hadd.symm
        · have h4 : ¬ (n + d < j) := by omega
          have h5 : ¬ (n + d = j) := by omega
          have h6 : ¬ (n - 1 < c) := by omega
          simp only [shiftUp, subst, h1, h2, h3, h4, h5, h6, ↓reduceIte]
          congr 1; omega
  | app t u iht ihu => simp only [shiftUp, subst, iht j c h, ihu j c h]
  | abs b ihb =>
    simp only [shiftUp, subst]
    have hb := ihb (j + 1) (c + 1) (by omega)
    have heq : j + 1 - d = j - d + 1 := by omega
    rw [heq] at hb
    rw [hb]

theorem subst_comp (i j : Nat) (hij : i ≤ j) (u s t : Term) :
    subst j u (subst i s t) = subst i (subst (j - i) u s) (subst (j + 1) u t) := by
  induction t generalizing i j with
  | var n =>
    by_cases h1 : n < i
    · have h2 : n < j := by omega
      have h3 : n < j + 1 := by omega
      simp [subst, h1, h2, h3]
    · by_cases h2 : n = i
      · subst h2
        have h3 : n < j + 1 := by omega
        simp only [subst, Nat.lt_irrefl, ↓reduceIte, h3]
        exact subst_shiftUp_ge j n 0 (by omega) u s
      · by_cases h3 : n < j + 1
        · have h4 : n - 1 < j := by omega
          simp [subst, h1, h2, h3, h4]
        · by_cases h4 : n = j + 1
          · subst h4
            simp only [subst, h1, h2, Nat.lt_irrefl, ↓reduceIte, Nat.add_sub_cancel]
            exact (subst_shiftUp_cancel i (j + 1) 0 (Nat.zero_le _) (by omega)
              (subst (j - i) u s) u).symm
          · have h5 : ¬ (n - 1 < j) := by omega
            have h6 : ¬ (n - 1 = j) := by omega
            have h7 : ¬ (n - 1 < i) := by omega
            have h8 : ¬ (n - 1 = i) := by omega
            simp [subst, h1, h2, h3, h4, h5, h6, h7, h8]
  | app t1 t2 ih1 ih2 => simp only [subst, ih1 i j hij, ih2 i j hij]
  | abs b ihb =>
    simp only [subst]
    have hb := ihb (i + 1) (j + 1) (by omega)
    have hsub : j + 1 - (i + 1) = j - i := by omega
    rw [hsub] at hb
    rw [hb]

theorem subst_noFreeAbove (j k : Nat) (hjk : k ≤ j) (s t : Term) (ht : NoFreeAbove k t) :
    subst j s t = t := by
  induction t generalizing j k with
  | var n =>
    simp only [NoFreeAbove] at ht
    simp only [subst]
    have hlt : n < j := by omega
    simp [hlt]
  | app t u iht ihu =>
    simp only [NoFreeAbove] at ht
    simp only [subst, iht j k hjk ht.1, ihu j k hjk ht.2]
  | abs b ihb =>
    simp only [NoFreeAbove] at ht
    simp only [subst, ihb (j + 1) (k + 1) (by omega) ht]

theorem subst_var0_self (j : Nat) (t : Term) (ht : NoFreeAbove (j + 1) t) :
    subst j (.var 0) t = t := by
  induction t generalizing j with
  | var n =>
    simp only [NoFreeAbove] at ht
    simp only [subst]
    by_cases h1 : n < j
    · simp [h1]
    · have h2 : n = j := by omega
      subst h2
      simp [shiftUp]
  | app t u iht ihu =>
    simp only [NoFreeAbove] at ht
    simp only [subst, iht j ht.1, ihu j ht.2]
  | abs b ihb =>
    simp only [NoFreeAbove] at ht
    simp only [subst, ihb (j + 1) ht]

theorem noFreeAbove_mono {k1 k2 : Nat} (h : k1 ≤ k2) {t : Term} (ht : NoFreeAbove k1 t) :
    NoFreeAbove k2 t := by
  induction t generalizing k1 k2 with
  | var n => simp only [NoFreeAbove] at ht ⊢; omega
  | app t u iht ihu => exact ⟨iht h ht.1, ihu h ht.2⟩
  | abs b ihb => exact ihb (by omega) ht

theorem noFreeAbove_shiftUp (d c k : Nat) {t : Term} (ht : NoFreeAbove k t) :
    NoFreeAbove (k + d) (shiftUp d c t) := by
  induction t generalizing c k with
  | var n =>
    simp only [NoFreeAbove] at ht
    simp only [shiftUp]
    split <;> simp only [NoFreeAbove] <;> omega
  | app t u iht ihu => exact ⟨iht c k ht.1, ihu c k ht.2⟩
  | abs b ihb =>
    simp only [NoFreeAbove] at ht
    simp only [shiftUp, NoFreeAbove]
    have h := ihb (c + 1) (k + 1) ht
    have heq : k + 1 + d = k + d + 1 := by omega
    rw [heq] at h
    exact h

theorem noFreeAbove_subst {j k : Nat} (hjk : j ≤ k) {s t : Term}
    (hs : NoFreeAbove (k - j) s) (ht : NoFreeAbove (k + 1) t) :
    NoFreeAbove k (subst j s t) := by
  induction t generalizing j k with
  | var n =>
    simp only [NoFreeAbove] at ht
    simp only [subst]
    by_cases h1 : n < j
    · simp only [h1, ↓reduceIte, NoFreeAbove]; omega
    · by_cases h2 : n = j
      · simp only [h2, Nat.lt_irrefl, ↓reduceIte]
        have hsh := noFreeAbove_shiftUp j 0 (k - j) hs
        have heq : k - j + j = k := by omega
        rw [heq] at hsh
        exact hsh
      · simp only [h1, h2, ↓reduceIte, NoFreeAbove]; omega
  | app t u iht ihu => exact ⟨iht hjk hs ht.1, ihu hjk hs ht.2⟩
  | abs b ihb =>
    simp only [NoFreeAbove] at ht
    simp only [subst, NoFreeAbove]
    have hsub : k + 1 - (j + 1) = k - j := by omega
    exact ihb (by omega) (by rw [hsub]; exact hs) ht

theorem noFreeAbove_betaStep {k : Nat} {t u : Term} (ht : NoFreeAbove k t) (hstep : BetaStep t u) :
    NoFreeAbove k u := by
  induction hstep generalizing k with
  | beta b a =>
    exact noFreeAbove_subst (Nat.zero_le k) (by simpa using ht.2) ht.1
  | appL _ ih => exact ⟨ih ht.1, ht.2⟩
  | appR _ ih => exact ⟨ht.1, ih ht.2⟩
  | abs _ ih => exact ih ht

theorem noFreeAbove_betaRed {k : Nat} {t u : Term} (ht : NoFreeAbove k t) (hred : BetaRed t u) :
    NoFreeAbove k u := by
  induction hred with
  | refl _ => exact ht
  | step hs _ ih => exact ih (noFreeAbove_betaStep ht hs)

theorem betaRed_trans {t u v : Term} (h1 : BetaRed t u) (h2 : BetaRed u v) : BetaRed t v := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact BetaRed.step hs (ih h2)

theorem betaRed_single {t u : Term} (h : BetaStep t u) : BetaRed t u :=
  BetaRed.step h (BetaRed.refl u)

theorem betaRed_appL {t t' u : Term} (h : BetaRed t t') : BetaRed (.app t u) (.app t' u) := by
  induction h with
  | refl _ => exact BetaRed.refl _
  | step hs _ ih => exact BetaRed.step (BetaStep.appL hs) ih

theorem betaRed_appR {t u u' : Term} (h : BetaRed u u') : BetaRed (.app t u) (.app t u') := by
  induction h with
  | refl _ => exact BetaRed.refl _
  | step hs _ ih => exact BetaRed.step (BetaStep.appR hs) ih

theorem betaRed_app {t t' u u' : Term} (ht : BetaRed t t') (hu : BetaRed u u') :
    BetaRed (.app t u) (.app t' u') :=
  betaRed_trans (betaRed_appL ht) (betaRed_appR hu)

theorem betaRed_abs {b b' : Term} (h : BetaRed b b') : BetaRed (.abs b) (.abs b') := by
  induction h with
  | refl _ => exact BetaRed.refl _
  | step hs _ ih => exact BetaRed.step (BetaStep.abs hs) ih

theorem betaEq_of_betaRed {t u : Term} (h : BetaRed t u) : BetaEq t u := by
  induction h with
  | refl _ => exact BetaEq.refl _
  | step hs _ ih => exact BetaEq.trans (BetaEq.ofStep hs) ih

theorem betaEq_appL {t t' u : Term} (h : BetaEq t t') : BetaEq (.app t u) (.app t' u) := by
  induction h with
  | ofStep hs => exact BetaEq.ofStep (BetaStep.appL hs)
  | refl _ => exact BetaEq.refl _
  | symm _ ih => exact BetaEq.symm ih
  | trans _ _ ih1 ih2 => exact BetaEq.trans ih1 ih2

theorem betaEq_appR {t u u' : Term} (h : BetaEq u u') : BetaEq (.app t u) (.app t u') := by
  induction h with
  | ofStep hs => exact BetaEq.ofStep (BetaStep.appR hs)
  | refl _ => exact BetaEq.refl _
  | symm _ ih => exact BetaEq.symm ih
  | trans _ _ ih1 ih2 => exact BetaEq.trans ih1 ih2

theorem betaStep_shiftUp (d c : Nat) {t u : Term} (h : BetaStep t u) :
    BetaStep (shiftUp d c t) (shiftUp d c u) := by
  induction h generalizing c with
  | beta b a =>
    simp only [shiftUp]
    rw [shiftUp_subst_ge d c 0 (Nat.zero_le c) a b]
    simp only [Nat.sub_zero]
    exact BetaStep.beta _ _
  | appL _ ih => exact BetaStep.appL (ih c)
  | appR _ ih => exact BetaStep.appR (ih c)
  | abs _ ih => exact BetaStep.abs (ih (c + 1))

theorem betaRed_shiftUp (d c : Nat) {t u : Term} (h : BetaRed t u) :
    BetaRed (shiftUp d c t) (shiftUp d c u) := by
  induction h with
  | refl _ => exact BetaRed.refl _
  | step hs _ ih => exact BetaRed.step (betaStep_shiftUp d c hs) ih

theorem betaStep_subst_left (j : Nat) (s : Term) {t t' : Term} (h : BetaStep t t') :
    BetaStep (subst j s t) (subst j s t') := by
  induction h generalizing j with
  | beta b a =>
    simp only [subst]
    rw [subst_comp 0 j (Nat.zero_le j) s a b]
    simp only [Nat.sub_zero]
    exact BetaStep.beta _ _
  | appL _ ih => exact BetaStep.appL (ih j)
  | appR _ ih => exact BetaStep.appR (ih j)
  | abs _ ih => exact BetaStep.abs (ih (j + 1))

theorem betaRed_subst_left (j : Nat) (s : Term) {t t' : Term} (h : BetaRed t t') :
    BetaRed (subst j s t) (subst j s t') := by
  induction h with
  | refl _ => exact BetaRed.refl _
  | step hs _ ih => exact BetaRed.step (betaStep_subst_left j s hs) ih

theorem betaRed_subst_right (j : Nat) {s s' : Term} (hs : BetaRed s s') (t : Term) :
    BetaRed (subst j s t) (subst j s' t) := by
  induction t generalizing j with
  | var n =>
    simp only [subst]
    split
    · exact BetaRed.refl _
    · split
      · exact betaRed_shiftUp j 0 hs
      · exact BetaRed.refl _
  | app t u iht ihu => exact betaRed_app (iht j) (ihu j)
  | abs b ihb => exact betaRed_abs (ihb (j + 1))

/-! Part 2: Church-Rosser for pure BetaRed via Takahashi parallel reduction -/

inductive ParRed : Term → Term → Prop where
  | var (n : Nat) : ParRed (.var n) (.var n)
  | app {t t' u u' : Term} : ParRed t t' → ParRed u u' → ParRed (.app t u) (.app t' u')
  | abs {b b' : Term} : ParRed b b' → ParRed (.abs b) (.abs b')
  | beta {b b' u u' : Term} : ParRed b b' → ParRed u u' → ParRed (.app (.abs b) u) (subst 0 u' b')

theorem parRed_refl (t : Term) : ParRed t t := by
  induction t with
  | var n => exact ParRed.var n
  | app _ _ iht ihu => exact ParRed.app iht ihu
  | abs _ ihb => exact ParRed.abs ihb

theorem parRed_of_betaStep {t u : Term} (h : BetaStep t u) : ParRed t u := by
  induction h with
  | beta b a => exact ParRed.beta (parRed_refl b) (parRed_refl a)
  | appL _ ih => exact ParRed.app ih (parRed_refl _)
  | appR _ ih => exact ParRed.app (parRed_refl _) ih
  | abs _ ih => exact ParRed.abs ih

theorem betaRed_of_parRed {t u : Term} (h : ParRed t u) : BetaRed t u := by
  induction h with
  | var _ => exact BetaRed.refl _
  | app _ _ iht ihu => exact betaRed_app iht ihu
  | abs _ ihb => exact betaRed_abs ihb
  | beta _ _ ihb ihu =>
    exact betaRed_trans (betaRed_app (betaRed_abs ihb) ihu) (betaRed_single (BetaStep.beta _ _))

theorem parRed_shiftUp (d c : Nat) {t t' : Term} (h : ParRed t t') :
    ParRed (shiftUp d c t) (shiftUp d c t') := by
  induction h generalizing c with
  | var n =>
    simp only [shiftUp]
    split <;> exact ParRed.var _
  | app _ _ iht ihu => exact ParRed.app (iht c) (ihu c)
  | abs _ ihb => exact ParRed.abs (ihb (c + 1))
  | beta _ _ ihb ihu =>
    simp only [shiftUp]
    rw [shiftUp_subst_ge d c 0 (Nat.zero_le c)]
    simp only [Nat.sub_zero]
    exact ParRed.beta (ihb (c + 1)) (ihu c)

theorem parRed_subst (j : Nat) {s s' t t' : Term} (hs : ParRed s s') (ht : ParRed t t') :
    ParRed (subst j s t) (subst j s' t') := by
  induction ht generalizing j with
  | var n =>
    simp only [subst]
    split
    · exact ParRed.var _
    · split
      · exact parRed_shiftUp j 0 hs
      · exact ParRed.var _
  | app _ _ iht ihu => exact ParRed.app (iht j) (ihu j)
  | abs _ ihb => exact ParRed.abs (ihb (j + 1))
  | beta _ _ ihb ihu =>
    simp only [subst]
    rw [subst_comp 0 j (Nat.zero_le j)]
    simp only [Nat.sub_zero]
    exact ParRed.beta (ihb (j + 1)) (ihu j)

def cd : Term → Term
  | .var n => .var n
  | .abs b => .abs (cd b)
  | .app (.abs b) u => subst 0 (cd u) (cd b)
  | .app t u => .app (cd t) (cd u)

theorem parRed_cd {t u : Term} (h : ParRed t u) : ParRed u (cd t) := by
  induction h with
  | var n => exact ParRed.var n
  | abs _ ihb => exact ParRed.abs ihb
  | beta _ _ ihb ihu => exact parRed_subst 0 ihu ihb
  | @app t t' u u' ht hu iht ihu =>
    cases ht with
    | abs hb =>
      simp only [cd]
      cases iht with
      | abs ihb => exact ParRed.beta ihb ihu
    | var n => exact ParRed.app iht ihu
    | app h1 h2 => exact ParRed.app iht ihu
    | beta h1 h2 => exact ParRed.app iht ihu

theorem parRed_diamond {t u1 u2 : Term} (h1 : ParRed t u1) (h2 : ParRed t u2) :
    ∃ w, ParRed u1 w ∧ ParRed u2 w :=
  ⟨cd t, parRed_cd h1, parRed_cd h2⟩

inductive ParRedStar : Term → Term → Prop where
  | refl (t : Term) : ParRedStar t t
  | step {t u v : Term} : ParRed t u → ParRedStar u v → ParRedStar t v

theorem parRedStar_trans {t u v : Term} (h1 : ParRedStar t u) (h2 : ParRedStar u v) :
    ParRedStar t v := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact ParRedStar.step hs (ih h2)

theorem parRedStar_strip {t u1 u2 : Term} (h1 : ParRed t u1) (h2 : ParRedStar t u2) :
    ∃ w, ParRedStar u1 w ∧ ParRed u2 w := by
  induction h2 generalizing u1 with
  | refl _ => exact ⟨u1, ParRedStar.refl u1, h1⟩
  | step hs _ ih =>
    let ⟨v, hv1, hv2⟩ := parRed_diamond h1 hs
    let ⟨w, hw1, hw2⟩ := ih hv2
    exact ⟨w, ParRedStar.step hv1 hw1, hw2⟩

theorem parRedStar_confluent {t u1 u2 : Term} (h1 : ParRedStar t u1) (h2 : ParRedStar t u2) :
    ∃ w, ParRedStar u1 w ∧ ParRedStar u2 w := by
  induction h1 generalizing u2 with
  | refl _ => exact ⟨u2, h2, ParRedStar.refl u2⟩
  | step hs _ ih =>
    let ⟨v, hv1, hv2⟩ := parRedStar_strip hs h2
    let ⟨w, hw1, hw2⟩ := ih hv1
    exact ⟨w, hw1, ParRedStar.step hv2 hw2⟩

theorem parRedStar_of_betaRed {t u : Term} (h : BetaRed t u) : ParRedStar t u := by
  induction h with
  | refl _ => exact ParRedStar.refl _
  | step hs _ ih => exact ParRedStar.step (parRed_of_betaStep hs) ih

theorem betaRed_of_parRedStar {t u : Term} (h : ParRedStar t u) : BetaRed t u := by
  induction h with
  | refl _ => exact BetaRed.refl _
  | step hs _ ih => exact betaRed_trans (betaRed_of_parRed hs) ih

theorem betaRed_confluent {t u1 u2 : Term} (h1 : BetaRed t u1) (h2 : BetaRed t u2) :
    ∃ w, BetaRed u1 w ∧ BetaRed u2 w := by
  let ⟨w, hw1, hw2⟩ := parRedStar_confluent (parRedStar_of_betaRed h1) (parRedStar_of_betaRed h2)
  exact ⟨w, betaRed_of_parRedStar hw1, betaRed_of_parRedStar hw2⟩

theorem church_rosser {t u : Term} (h : BetaEq t u) : ∃ w, BetaRed t w ∧ BetaRed u w := by
  induction h with
  | ofStep hs => exact ⟨_, betaRed_single hs, BetaRed.refl _⟩
  | refl t => exact ⟨t, BetaRed.refl t, BetaRed.refl t⟩
  | symm _ ih =>
    let ⟨w, h1, h2⟩ := ih
    exact ⟨w, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    let ⟨w1, ht, hu1⟩ := ih1
    let ⟨w2, hu2, hv⟩ := ih2
    let ⟨w, hw1, hw2⟩ := betaRed_confluent hu1 hu2
    exact ⟨w, betaRed_trans ht hw1, betaRed_trans hv hw2⟩

theorem betaRed_of_nf {t u : Term} (hnf : IsBetaNF t) (h : BetaRed t u) : t = u := by
  cases h with
  | refl _ => rfl
  | step hs _ => exact False.elim (hnf _ hs)

theorem betaRed_of_hasBetaNF {t nf : Term} (h : HasBetaNF t nf) : BetaRed t nf := by
  let ⟨w, htw, hnfw⟩ := church_rosser h.1
  have heq : nf = w := betaRed_of_nf h.2 hnfw
  subst heq
  exact htw

/-! Part 3: Wadsworth numeric-indexed lambda-calculus (ITerm) -/

inductive ITerm where
  | var (n : Nat) (k : Nat)
  | app (t u : ITerm) (k : Nat)
  | abs (body : ITerm) (k : Nat)
  | bot
  deriving DecidableEq

def idx : ITerm → Nat
  | .var _ k => k
  | .app _ _ k => k
  | .abs _ k => k
  | .bot => 0

def cap (k : Nat) : ITerm → ITerm
  | .var n j => .var n (min k j)
  | .app t u j => .app t u (min k j)
  | .abs b j => .abs b (min k j)
  | .bot => .bot

def rlift (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

def irename (ρ : Nat → Nat) : ITerm → ITerm
  | .var n k => .var (ρ n) k
  | .app t u k => .app (irename ρ t) (irename ρ u) k
  | .abs b k => .abs (irename (rlift ρ) b) k
  | .bot => .bot

def ishiftUp (d c : Nat) : ITerm → ITerm :=
  irename (fun n => if n < c then n else n + d)

def isubst (j : Nat) (s : ITerm) : ITerm → ITerm
  | .var n k =>
    if n < j then .var n k
    else if n = j then cap k (ishiftUp j 0 s)
    else .var (n - 1) k
  | .app t u k => .app (isubst j s t) (isubst j s u) k
  | .abs b k => .abs (isubst (j + 1) s b) k
  | .bot => .bot

def ilift (σ : Nat → Sum Nat ITerm) : Nat → Sum Nat ITerm
  | 0 => .inl 0
  | m + 1 =>
    match σ m with
    | .inl r => .inl (r + 1)
    | .inr s => .inr (irename (· + 1) s)

def isubstSim (σ : Nat → Sum Nat ITerm) : ITerm → ITerm
  | .var n k =>
    match σ n with
    | .inl m => .var m k
    | .inr s => cap k s
  | .app t u k => .app (isubstSim σ t) (isubstSim σ u) k
  | .abs b k => .abs (isubstSim (ilift σ) b) k
  | .bot => .bot

theorem cap_cap (k j : Nat) (t : ITerm) : cap k (cap j t) = cap (min k j) t := by
  cases t <;> simp [cap, Nat.min_assoc]

theorem cap_idx (t : ITerm) : cap (idx t) t = t := by
  cases t <;> simp [cap, idx]

theorem idx_cap (k : Nat) (t : ITerm) : idx (cap k t) = min k (idx t) := by
  cases t <;> simp [cap, idx]

theorem irename_id (t : ITerm) : irename id t = t := by
  have hgen : ∀ (ρ : Nat → Nat), (∀ n, ρ n = n) → ∀ t, irename ρ t = t := by
    intro ρ hρ t
    induction t generalizing ρ with
    | var n k => simp [irename, hρ]
    | app t u _ iht ihu => simp [irename, iht ρ hρ, ihu ρ hρ]
    | abs b _ ihb =>
      simp only [irename]
      rw [ihb (rlift ρ) (fun n => by cases n with | zero => rfl | succ m => simp [rlift, hρ])]
    | bot => rfl
  exact hgen id (fun _ => rfl) t

theorem irename_comp (ρ1 ρ2 : Nat → Nat) (t : ITerm) :
    irename ρ1 (irename ρ2 t) = irename (fun n => ρ1 (ρ2 n)) t := by
  induction t generalizing ρ1 ρ2 with
  | var n k => rfl
  | app t u _ iht ihu => simp [irename, iht, ihu]
  | abs b _ ihb =>
    simp only [irename]
    rw [ihb (rlift ρ1) (rlift ρ2)]
    have hfun : (fun n => rlift ρ1 (rlift ρ2 n)) = rlift (fun n => ρ1 (ρ2 n)) := by
      funext n; cases n <;> rfl
    rw [hfun]
  | bot => rfl

theorem irename_ext {ρ1 ρ2 : Nat → Nat} (h : ∀ n, ρ1 n = ρ2 n) (t : ITerm) :
    irename ρ1 t = irename ρ2 t := by
  have hfun : ρ1 = ρ2 := funext h
  rw [hfun]

theorem irename_cap (ρ : Nat → Nat) (k : Nat) (t : ITerm) :
    irename ρ (cap k t) = cap k (irename ρ t) := by
  cases t <;> rfl

theorem ishiftUp_zero (c : Nat) (t : ITerm) : ishiftUp 0 c t = t := by
  have h : (fun n => if n < c then n else n + 0) = id := by
    funext n; split <;> simp
  simp only [ishiftUp, h]
  exact irename_id t

theorem ishiftUp_add_zero (d1 d2 : Nat) (t : ITerm) :
    ishiftUp d1 0 (ishiftUp d2 0 t) = ishiftUp (d1 + d2) 0 t := by
  simp only [ishiftUp, irename_comp]
  apply irename_ext
  intro n
  simp only [Nat.not_lt_zero, ↓reduceIte]
  omega

theorem cap_isubst (k j : Nat) (s t : ITerm) :
    cap k (isubst j s t) = isubst j s (cap k t) := by
  cases t with
  | var n m =>
    by_cases h1 : n < j
    · simp [cap, isubst, h1]
    · by_cases h2 : n = j
      · change cap k (if n < j then _ else if n = j then cap m (ishiftUp j 0 s) else _) =
          if n < j then _ else if n = j then cap (min k m) (ishiftUp j 0 s) else _
        simp only [h2, Nat.lt_irrefl, ↓reduceIte]
        exact cap_cap k m _
      · simp [cap, isubst, h1, h2]
  | app t u m => rfl
  | abs b m => rfl
  | bot => rfl

theorem ishiftUp_succ_eq (d c : Nat) :
    rlift (fun n => if n < c then n else n + d) = (fun n => if n < c + 1 then n else n + d) := by
  funext n
  cases n with
  | zero => simp [rlift]
  | succ m =>
    simp only [rlift]
    split <;> split <;> omega

theorem irename_ishiftUp_zero (ρ : Nat → Nat) (j : Nat) (s : ITerm) :
    irename (Nat.repeat rlift j ρ) (ishiftUp j 0 s) = ishiftUp j 0 (irename ρ s) := by
  simp only [ishiftUp, irename_comp]
  apply irename_ext
  intro n
  simp only [Nat.not_lt_zero, ↓reduceIte]
  induction j generalizing n with
  | zero => simp [Nat.repeat]
  | succ j ih =>
    have hstep : Nat.repeat rlift (j + 1) ρ (n + (j + 1)) =
        rlift (Nat.repeat rlift j ρ) ((n + j) + 1) := by
      have : n + (j + 1) = n + j + 1 := by omega
      rw [this]; rfl
    rw [hstep, rlift, ih n]
    omega

theorem irename_isubst (ρ : Nat → Nat) (j : Nat) (s t : ITerm) :
    irename (Nat.repeat rlift j ρ) (isubst j s t) =
    isubst j (irename ρ s) (irename (Nat.repeat rlift (j + 1) ρ) t) := by
  have hrlift_lt : ∀ (k : Nat) (n : Nat), n < k → Nat.repeat rlift k ρ n = n := by
    intro k
    induction k with
    | zero => intro n h; omega
    | succ k ih =>
      intro n h
      cases n with
      | zero => rfl
      | succ m => simp only [Nat.repeat, rlift]; rw [ih m (by omega)]
  have hrlift_ge : ∀ (k : Nat) (n : Nat), k ≤ n → Nat.repeat rlift k ρ n = ρ (n - k) + k := by
    intro k
    induction k with
    | zero => intro n _; simp [Nat.repeat]
    | succ k ih =>
      intro n h
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.repeat, rlift]
        rw [ih m (by omega)]
        have : m + 1 - (k + 1) = m - k := by omega
        rw [this]; omega
  induction t generalizing j with
  | var n k =>
    simp only [isubst, irename]
    by_cases h1 : n < j
    · have h2 : n < j + 1 := by omega
      rw [hrlift_lt (j + 1) n h2]
      simp only [h1, ↓reduceIte, irename, hrlift_lt j n h1]
    · by_cases h2 : n = j
      · subst h2
        have h3 : n < n + 1 := by omega
        rw [hrlift_lt (n + 1) n h3]
        simp only [Nat.lt_irrefl, ↓reduceIte, irename_cap]
        rw [irename_ishiftUp_zero ρ n s]
      · have hge : j + 1 ≤ n := by omega
        have hge2 : j ≤ n - 1 := by omega
        rw [hrlift_ge (j + 1) n hge]
        have hlt1 : ¬ (ρ (n - (j + 1)) + (j + 1) < j) := by omega
        have heq1 : ¬ (ρ (n - (j + 1)) + (j + 1) = j) := by omega
        simp only [h1, h2, hlt1, heq1, ↓reduceIte, irename]
        rw [hrlift_ge j (n - 1) hge2]
        have hsub : n - 1 - j = n - (j + 1) := by omega
        rw [hsub]
        congr 1
  | app t u _ iht ihu => simp only [isubst, irename, iht j, ihu j]
  | abs b _ ihb =>
    simp only [isubst, irename]
    have h1 : rlift (Nat.repeat rlift j ρ) = Nat.repeat rlift (j + 1) ρ := rfl
    have h2 : rlift (Nat.repeat rlift (j + 1) ρ) = Nat.repeat rlift (j + 2) ρ := rfl
    rw [h1, h2, ihb (j + 1)]
  | bot => rfl

theorem isubst_ishiftUp_cancel (j d : Nat) (h : j < d) (s t : ITerm) :
    isubst j s (ishiftUp d 0 t) = ishiftUp (d - 1) 0 t := by
  have hgen : ∀ (t : ITerm) (j c : Nat), c ≤ j → j < c + d →
      isubst j s (ishiftUp d c t) = ishiftUp (d - 1) c t := by
    intro t
    induction t with
    | var n k =>
      intro j c hlo hhi
      by_cases h1 : n < c
      · have h2 : n < j := by omega
        simp [ishiftUp, irename, isubst, h1, h2]
      · have h2 : ¬ (n + d < j) := by omega
        have h3 : ¬ (n + d = j) := by omega
        simp only [ishiftUp, irename, isubst, h1, h2, h3, ↓reduceIte]
        congr 1; omega
    | app t u _ iht ihu =>
      intro j c hlo hhi
      simp only [ishiftUp, irename, isubst]
      have h1 := iht j c hlo hhi
      have h2 := ihu j c hlo hhi
      simp only [ishiftUp] at h1 h2
      rw [h1, h2]
    | abs b _ ihb =>
      intro j c hlo hhi
      simp only [ishiftUp, irename, isubst, ishiftUp_succ_eq]
      have hb := ihb (j + 1) (c + 1) (by omega) (by omega)
      simp only [ishiftUp] at hb
      rw [hb]
    | bot => intro _ _ _ _; rfl
  exact hgen t j 0 (Nat.zero_le j) (by omega)

theorem isubst_ishiftUp_ge (j d : Nat) (h : d ≤ j) (s t : ITerm) :
    isubst j s (ishiftUp d 0 t) = ishiftUp d 0 (isubst (j - d) s t) := by
  have hgen : ∀ (t : ITerm) (j c : Nat), c + d ≤ j →
      isubst j s (ishiftUp d c t) = ishiftUp d c (isubst (j - d) s t) := by
    intro t
    induction t with
    | var n k =>
      intro j c hcd
      by_cases h1 : n < c
      · have h2 : n < j := by omega
        have h3 : n < j - d := by omega
        simp [ishiftUp, irename, isubst, h1, h2, h3]
      · by_cases h2 : n < j - d
        · have h3 : n + d < j := by omega
          simp [ishiftUp, irename, isubst, h1, h2, h3]
        · by_cases h3 : n = j - d
          · subst h3
            have h1' : ¬ (j - d < c) := by omega
            have h4 : j - d + d = j := by omega
            simp only [ishiftUp, irename, isubst, h1', h4, Nat.lt_irrefl, ↓reduceIte, irename_cap]
            congr 1
            simp only [irename_comp]
            apply irename_ext
            intro x
            simp only [Nat.not_lt_zero, ↓reduceIte]
            have hnot : ¬ (x + (j - d) < c) := by omega
            simp only [hnot, ↓reduceIte]
            omega
          · have h4 : ¬ (n + d < j) := by omega
            have h5 : ¬ (n + d = j) := by omega
            have h6 : ¬ (n - 1 < c) := by omega
            simp only [ishiftUp, irename, isubst, h1, h2, h3, h4, h5, h6, ↓reduceIte]
            congr 1; omega
    | app t u _ iht ihu =>
      intro j c hcd
      simp only [ishiftUp, irename, isubst]
      have h1 := iht j c hcd
      have h2 := ihu j c hcd
      simp only [ishiftUp] at h1 h2
      rw [h1, h2]
    | abs b _ ihb =>
      intro j c hcd
      simp only [ishiftUp, irename, isubst, ishiftUp_succ_eq]
      have hb := ihb (j + 1) (c + 1) (by omega)
      have heq : j + 1 - d = j - d + 1 := by omega
      rw [heq] at hb
      simp only [ishiftUp] at hb
      rw [hb]
    | bot => intro _ _ _; rfl
  exact hgen t j 0 (by omega)

theorem isubst_comp (i j : Nat) (hij : i ≤ j) (u s t : ITerm) :
    isubst j u (isubst i s t) = isubst i (isubst (j - i) u s) (isubst (j + 1) u t) := by
  induction t generalizing i j with
  | var n k =>
    by_cases h1 : n < i
    · have h2 : n < j := by omega
      have h3 : n < j + 1 := by omega
      simp [isubst, h1, h2, h3]
    · by_cases h2 : n = i
      · subst h2
        have h3 : n < j + 1 := by omega
        simp only [isubst, Nat.lt_irrefl, ↓reduceIte, h3]
        rw [← cap_isubst k j u (ishiftUp n 0 s)]
        rw [isubst_ishiftUp_ge j n hij u s]
      · by_cases h3 : n < j + 1
        · have h4 : n - 1 < j := by omega
          simp [isubst, h1, h2, h3, h4]
        · by_cases h4 : n = j + 1
          · subst h4
            simp only [isubst, h1, h2, Nat.lt_irrefl, ↓reduceIte, Nat.add_sub_cancel]
            rw [← cap_isubst k i (isubst (j - i) u s) (ishiftUp (j + 1) 0 u)]
            rw [isubst_ishiftUp_cancel i (j + 1) (by omega)]
            simp
          · have h5 : ¬ (n - 1 < j) := by omega
            have h6 : ¬ (n - 1 = j) := by omega
            have h7 : ¬ (n - 1 < i) := by omega
            have h8 : ¬ (n - 1 = i) := by omega
            simp [isubst, h1, h2, h3, h4, h5, h6, h7, h8]
  | app t1 t2 _ ih1 ih2 => simp only [isubst, ih1 i j hij, ih2 i j hij]
  | abs b _ ihb =>
    simp only [isubst]
    have hb := ihb (i + 1) (j + 1) (by omega)
    have hsub : j + 1 - (i + 1) = j - i := by omega
    rw [hsub] at hb
    rw [hb]
  | bot => rfl

theorem isubstSim_id (t : ITerm) : isubstSim (fun n => .inl n) t = t := by
  have hgen : ∀ (σ : Nat → Sum Nat ITerm), (∀ n, σ n = .inl n) → ∀ t, isubstSim σ t = t := by
    intro σ hσ t
    induction t generalizing σ with
    | var n k => simp [isubstSim, hσ]
    | app t u _ iht ihu => simp [isubstSim, iht σ hσ, ihu σ hσ]
    | abs b _ ihb =>
      simp only [isubstSim]
      rw [ihb (ilift σ) (fun n => by cases n with | zero => rfl | succ m => simp [ilift, hσ])]
    | bot => rfl
  exact hgen (fun n => .inl n) (fun _ => rfl) t

theorem irename_isubstSim (ρ : Nat → Nat) (σ : Nat → Sum Nat ITerm) (t : ITerm) :
    irename ρ (isubstSim σ t) =
    isubstSim (fun n => match σ n with
      | .inl m => .inl (ρ m)
      | .inr s => .inr (irename ρ s)) t := by
  induction t generalizing ρ σ with
  | var n k =>
    simp only [isubstSim]
    cases σ n with
    | inl m => rfl
    | inr s => exact irename_cap ρ k s
  | app t u _ iht ihu => simp only [isubstSim, irename, iht ρ σ, ihu ρ σ]
  | abs b _ ihb =>
    simp only [isubstSim, irename]
    rw [ihb (rlift ρ) (ilift σ)]
    congr 1
    have hfun :
        (fun n => match ilift σ n with
          | .inl m => .inl (rlift ρ m)
          | .inr s => .inr (irename (rlift ρ) s)) =
        ilift (fun n => match σ n with | .inl m => .inl (ρ m) | .inr s => .inr (irename ρ s)) := by
      funext n
      cases n with
      | zero => rfl
      | succ m =>
        simp only [ilift]
        cases σ m with
        | inl r => rfl
        | inr s =>
          dsimp only
          rw [irename_comp, irename_comp]
          rfl
    rw [hfun]
  | bot => rfl

def icons (s : ITerm) (σ : Nat → Sum Nat ITerm) : Nat → Sum Nat ITerm
  | 0 => .inr s
  | n + 1 => σ n

theorem isubst_zero_isubstSim_ilift (s : ITerm) (σ : Nat → Sum Nat ITerm) (b : ITerm) :
    isubst 0 s (isubstSim (ilift σ) b) = isubstSim (icons s σ) b := by
  have hgen : ∀ (j : Nat) (t : ITerm),
      isubst j s (isubstSim (Nat.repeat ilift (j + 1) σ) t) =
      isubstSim (Nat.repeat ilift j (icons s σ)) t := by
    have hilift_lt : ∀ (k : Nat) (τ : Nat → Sum Nat ITerm) (n : Nat),
        n < k → Nat.repeat ilift k τ n = .inl n := by
      intro k
      induction k with
      | zero => intro _ n h; omega
      | succ k ih =>
        intro τ n h
        cases n with
        | zero => rfl
        | succ m => simp only [Nat.repeat, ilift]; rw [ih τ m (by omega)]
    have hilift_ge : ∀ (k : Nat) (τ : Nat → Sum Nat ITerm) (n : Nat),
        k ≤ n → Nat.repeat ilift k τ n =
          match τ (n - k) with
          | .inl r => .inl (r + k)
          | .inr u => .inr (ishiftUp k 0 u) := by
      intro k
      induction k with
      | zero =>
        intro τ n _
        simp only [Nat.repeat, Nat.sub_zero, Nat.add_zero]
        cases τ n with
        | inl r => rfl
        | inr u => simp [ishiftUp_zero]
      | succ k ih =>
        intro τ n h
        cases n with
        | zero => omega
        | succ m =>
          simp only [Nat.repeat, ilift]
          rw [ih τ m (by omega)]
          have hsub : m + 1 - (k + 1) = m - k := by omega
          rw [hsub]
          cases τ (m - k) with
          | inl r => rfl
          | inr u =>
            simp only [ishiftUp, irename_comp, Nat.not_lt_zero, ↓reduceIte]
            rfl
    intro j t
    induction t generalizing j with
    | var n k =>
      simp only [isubstSim]
      by_cases h1 : n < j
      · rw [hilift_lt (j + 1) σ n (by omega), hilift_lt j (icons s σ) n h1]
        simp [isubst, h1]
      · by_cases h2 : n = j
        · subst h2
          rw [hilift_lt (n + 1) σ n (by omega), hilift_ge n (icons s σ) n (Nat.le_refl n)]
          simp [Nat.sub_self, icons, isubst]
        · rw [hilift_ge (j + 1) σ n (by omega), hilift_ge j (icons s σ) n (by omega)]
          have hpos : n - j = (n - (j + 1)) + 1 := by omega
          rw [hpos]
          simp only [icons]
          cases σ (n - (j + 1)) with
          | inl r =>
            simp only [isubst]
            have hlt : ¬ (r + (j + 1) < j) := by omega
            have heq : ¬ (r + (j + 1) = j) := by omega
            simp only [hlt, heq, ↓reduceIte]
            congr 1
          | inr u =>
            rw [← cap_isubst k j s (ishiftUp (j + 1) 0 u)]
            rw [isubst_ishiftUp_cancel j (j + 1) (by omega) s u]
            simp
    | app t u _ iht ihu => simp only [isubstSim, isubst, iht j, ihu j]
    | abs b' _ ihb =>
      simp only [isubstSim, isubst]
      exact congrArg (fun x => ITerm.abs x _) (ihb (j + 1))
    | bot => rfl
  exact hgen 0 b

/-- One-step indexed reduction on ITerm. -/
inductive IStep : ITerm → ITerm → Prop where
  | beta_succ (b u : ITerm) (k m : Nat) :
      IStep (.app (.abs b (k + 1)) u m) (cap (min m k) (isubst 0 (cap k u) b))
  | beta_zero (b u : ITerm) (m : Nat) :
      IStep (.app (.abs b 0) u m) .bot
  | app_bot (u : ITerm) (m : Nat) :
      IStep (.app .bot u m) .bot
  | abs_bot (m : Nat) :
      IStep (.abs .bot m) .bot
  | appL {t t' u : ITerm} {m : Nat} : IStep t t' → IStep (.app t u m) (.app t' u m)
  | appR {t u u' : ITerm} {m : Nat} : IStep u u' → IStep (.app t u m) (.app t u' m)
  | abs {b b' : ITerm} {m : Nat} : IStep b b' → IStep (.abs b m) (.abs b' m)

inductive IRed : ITerm → ITerm → Prop where
  | refl (t : ITerm) : IRed t t
  | step {t u v : ITerm} : IStep t u → IRed u v → IRed t v

theorem iRed_trans {t u v : ITerm} (h1 : IRed t u) (h2 : IRed u v) : IRed t v := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact IRed.step hs (ih h2)

theorem iRed_single {t u : ITerm} (h : IStep t u) : IRed t u :=
  IRed.step h (IRed.refl u)

theorem iRed_appL {t t' u : ITerm} {m : Nat} (h : IRed t t') : IRed (.app t u m) (.app t' u m) := by
  induction h with
  | refl _ => exact IRed.refl _
  | step hs _ ih => exact IRed.step (IStep.appL hs) ih

theorem iRed_appR {t u u' : ITerm} {m : Nat} (h : IRed u u') : IRed (.app t u m) (.app t u' m) := by
  induction h with
  | refl _ => exact IRed.refl _
  | step hs _ ih => exact IRed.step (IStep.appR hs) ih

theorem iRed_app {t t' u u' : ITerm} {m : Nat} (ht : IRed t t') (hu : IRed u u') :
    IRed (.app t u m) (.app t' u' m) :=
  iRed_trans (iRed_appL ht) (iRed_appR hu)

theorem iRed_abs {b b' : ITerm} {m : Nat} (h : IRed b b') : IRed (.abs b m) (.abs b' m) := by
  induction h with
  | refl _ => exact IRed.refl _
  | step hs _ ih => exact IRed.step (IStep.abs hs) ih

theorem iStep_cap (k : Nat) {t t' : ITerm} (h : IStep t t') : IStep (cap k t) (cap k t') := by
  cases h with
  | beta_succ b u r m =>
    rw [cap_cap]
    have hmin : min k (min m r) = min (min k m) r := (Nat.min_assoc k m r).symm
    rw [hmin]
    exact IStep.beta_succ b u r (min k m)
  | beta_zero b u m => exact IStep.beta_zero b u (min k m)
  | app_bot u m => exact IStep.app_bot u (min k m)
  | abs_bot m => exact IStep.abs_bot (min k m)
  | appL hs => exact IStep.appL hs
  | appR hs => exact IStep.appR hs
  | abs hs => exact IStep.abs hs

theorem iStep_cap_inv (k : Nat) {t w : ITerm} (h : IStep (cap k t) w) :
    ∃ t', IStep t t' ∧ w = cap k t' := by
  cases t with
  | var n j => cases h
  | bot => cases h
  | abs b j =>
    cases h with
    | abs_bot _ => exact ⟨.bot, IStep.abs_bot j, rfl⟩
    | abs hs => exact ⟨.abs _ j, IStep.abs hs, rfl⟩
  | app t1 t2 j =>
    cases h with
    | beta_succ b _ r _ =>
      have hmin : min k (min j r) = min (min k j) r := (Nat.min_assoc k j r).symm
      exact ⟨cap (min j r) (isubst 0 (cap r t2) b), IStep.beta_succ b t2 r j, by rw [cap_cap, hmin]⟩
    | beta_zero b _ _ => exact ⟨.bot, IStep.beta_zero b t2 j, rfl⟩
    | app_bot _ _ => exact ⟨.bot, IStep.app_bot t2 j, rfl⟩
    | appL hs => exact ⟨.app _ t2 j, IStep.appL hs, rfl⟩
    | appR hs => exact ⟨.app t1 _ j, IStep.appR hs, rfl⟩

theorem iRed_cap (k : Nat) {t t' : ITerm} (h : IRed t t') : IRed (cap k t) (cap k t') := by
  induction h with
  | refl _ => exact IRed.refl _
  | step hs _ ih => exact IRed.step (iStep_cap k hs) ih

theorem iStep_irename (ρ : Nat → Nat) {t t' : ITerm} (h : IStep t t') :
    IStep (irename ρ t) (irename ρ t') := by
  induction h generalizing ρ with
  | beta_succ b u k m =>
    simp only [irename, irename_cap]
    have hsub := irename_isubst ρ 0 (cap k u) b
    simp only [Nat.repeat, irename_cap] at hsub
    rw [hsub]
    exact IStep.beta_succ _ _ k m
  | beta_zero b u m => exact IStep.beta_zero _ _ m
  | app_bot u m => exact IStep.app_bot _ m
  | abs_bot m => exact IStep.abs_bot m
  | appL _ ih => exact IStep.appL (ih ρ)
  | appR _ ih => exact IStep.appR (ih ρ)
  | abs _ ih => exact IStep.abs (ih (rlift ρ))

theorem iStep_irename_inv (ρ : Nat → Nat) {t w : ITerm} (h : IStep (irename ρ t) w) :
    ∃ t', IStep t t' ∧ w = irename ρ t' := by
  generalize heq : irename ρ t = s at h
  induction h generalizing ρ t with
  | beta_succ b u r m =>
    cases t with
    | var _ _ => cases heq
    | bot => cases heq
    | abs _ _ => cases heq
    | app t1 t2 m0 =>
      simp only [irename, ITerm.app.injEq] at heq
      let ⟨h1, h2, hm⟩ := heq
      subst hm
      subst h2
      cases t1 with
      | var _ _ => cases h1
      | bot => cases h1
      | app _ _ _ => cases h1
      | abs b0 r0 =>
        simp only [irename, ITerm.abs.injEq] at h1
        let ⟨hb, hr⟩ := h1
        subst hb
        subst hr
        refine ⟨cap (min m0 r) (isubst 0 (cap r t2) b0), IStep.beta_succ b0 t2 r m0, ?_⟩
        rw [irename_cap]
        have hsub := irename_isubst ρ 0 (cap r t2) b0
        simp only [Nat.repeat, irename_cap] at hsub
        rw [hsub]
  | beta_zero b u m =>
    cases t with
    | var _ _ => cases heq
    | bot => cases heq
    | abs _ _ => cases heq
    | app t1 t2 m0 =>
      simp only [irename, ITerm.app.injEq] at heq
      let ⟨h1, _, hm⟩ := heq
      subst hm
      cases t1 with
      | var _ _ => cases h1
      | bot => cases h1
      | app _ _ _ => cases h1
      | abs b0 r0 =>
        simp only [irename, ITerm.abs.injEq] at h1
        let ⟨_, hr⟩ := h1
        subst hr
        exact ⟨.bot, IStep.beta_zero b0 t2 m0, rfl⟩
  | app_bot u m =>
    cases t with
    | var _ _ => cases heq
    | bot => cases heq
    | abs _ _ => cases heq
    | app t1 t2 m0 =>
      simp only [irename, ITerm.app.injEq] at heq
      let ⟨h1, _, hm⟩ := heq
      subst hm
      cases t1 with
      | bot => exact ⟨.bot, IStep.app_bot t2 m0, rfl⟩
      | var _ _ => cases h1
      | app _ _ _ => cases h1
      | abs _ _ => cases h1
  | abs_bot m =>
    cases t with
    | var _ _ => cases heq
    | bot => cases heq
    | app _ _ _ => cases heq
    | abs b0 m0 =>
      simp only [irename, ITerm.abs.injEq] at heq
      let ⟨hb, hm⟩ := heq
      subst hm
      cases b0 with
      | bot => exact ⟨.bot, IStep.abs_bot m0, rfl⟩
      | var _ _ => cases hb
      | app _ _ _ => cases hb
      | abs _ _ => cases hb
  | appL _ ih =>
    cases t with
    | var _ _ => cases heq
    | bot => cases heq
    | abs _ _ => cases heq
    | app t1 t2 m0 =>
      simp only [irename, ITerm.app.injEq] at heq
      let ⟨h1, h2, hm⟩ := heq
      subst hm
      subst h2
      let ⟨t1', ht1', hweq⟩ := ih ρ h1
      exact ⟨.app t1' t2 m0, IStep.appL ht1', by simp [irename, hweq]⟩
  | appR _ ih =>
    cases t with
    | var _ _ => cases heq
    | bot => cases heq
    | abs _ _ => cases heq
    | app t1 t2 m0 =>
      simp only [irename, ITerm.app.injEq] at heq
      let ⟨h1, h2, hm⟩ := heq
      subst hm
      subst h1
      let ⟨t2', ht2', hweq⟩ := ih ρ h2
      exact ⟨.app t1 t2' m0, IStep.appR ht2', by simp [irename, hweq]⟩
  | abs _ ih =>
    cases t with
    | var _ _ => cases heq
    | bot => cases heq
    | app _ _ _ => cases heq
    | abs b0 m0 =>
      simp only [irename, ITerm.abs.injEq] at heq
      let ⟨hb, hm⟩ := heq
      subst hm
      let ⟨b0', hb0', hweq⟩ := ih (rlift ρ) hb
      exact ⟨.abs b0' m0, IStep.abs hb0', by simp [irename, hweq]⟩

theorem iRed_irename (ρ : Nat → Nat) {t t' : ITerm} (h : IRed t t') :
    IRed (irename ρ t) (irename ρ t') := by
  induction h with
  | refl _ => exact IRed.refl _
  | step hs _ ih => exact IRed.step (iStep_irename ρ hs) ih

theorem iStep_isubst_left (j : Nat) (s : ITerm) {t t' : ITerm} (h : IStep t t') :
    IStep (isubst j s t) (isubst j s t') := by
  induction h generalizing j with
  | beta_succ b u k m =>
    simp only [isubst]
    rw [← cap_isubst (min m k) j s (isubst 0 (cap k u) b)]
    rw [isubst_comp 0 j (Nat.zero_le j) s (cap k u) b]
    rw [Nat.sub_zero, ← cap_isubst k j s u]
    exact IStep.beta_succ _ _ k m
  | beta_zero b u m => exact IStep.beta_zero _ _ m
  | app_bot u m => exact IStep.app_bot _ m
  | abs_bot m => exact IStep.abs_bot m
  | appL _ ih => exact IStep.appL (ih j)
  | appR _ ih => exact IStep.appR (ih j)
  | abs _ ih => exact IStep.abs (ih (j + 1))

theorem iRed_isubst_left (j : Nat) (s : ITerm) {t t' : ITerm} (h : IRed t t') :
    IRed (isubst j s t) (isubst j s t') := by
  induction h with
  | refl _ => exact IRed.refl _
  | step hs _ ih => exact IRed.step (iStep_isubst_left j s hs) ih

theorem iRed_isubst_right (j : Nat) {s s' : ITerm} (hs : IRed s s') (t : ITerm) :
    IRed (isubst j s t) (isubst j s' t) := by
  induction t generalizing j with
  | var n k =>
    simp only [isubst]
    split
    · exact IRed.refl _
    · split
      · exact iRed_cap k (iRed_irename _ hs)
      · exact IRed.refl _
  | app t u _ iht ihu => exact iRed_app (iht j) (ihu j)
  | abs b _ ihb => exact iRed_abs (ihb (j + 1))
  | bot => exact IRed.refl _

/-! Part 4: Strong Normalization and Confluence of ITerm -/

inductive SN : ITerm → Prop where
  | intro : (∀ t', IStep t t' → SN t') → SN t

theorem sn_step {t t' : ITerm} (h : SN t) (hs : IStep t t') : SN t' := by
  cases h with
  | intro f => exact f t' hs

theorem sn_bot : SN .bot :=
  SN.intro (fun _ h => by cases h)

theorem sn_cap (k : Nat) {t : ITerm} (h : SN t) : SN (cap k t) := by
  induction h with
  | intro _ ih =>
    apply SN.intro
    intro w hw
    let ⟨t', ht', hweq⟩ := iStep_cap_inv k hw
    subst hweq
    exact ih t' ht'

theorem sn_irename (ρ : Nat → Nat) {t : ITerm} (h : SN t) : SN (irename ρ t) := by
  induction h with
  | intro _ ih =>
    apply SN.intro
    intro w hw
    let ⟨t', ht', hweq⟩ := iStep_irename_inv ρ hw
    subst hweq
    exact ih t' ht'

theorem sn_abs (m : Nat) {b : ITerm} (h : SN b) : SN (.abs b m) := by
  induction h with
  | intro _ ih =>
    apply SN.intro
    intro w hw
    cases hw with
    | abs_bot _ => exact sn_bot
    | abs hs => exact ih _ hs

def Neutral : ITerm → Prop
  | .var _ _ => True
  | .app _ _ _ => True
  | .abs _ _ => False
  | .bot => False

theorem neutral_cap (k : Nat) {t : ITerm} (h : Neutral t) : Neutral (cap k t) := by
  cases t <;> exact h

theorem neutral_irename (ρ : Nat → Nat) {t : ITerm} (h : Neutral t) : Neutral (irename ρ t) := by
  cases t <;> exact h

/-- Kripke-monotone indexed reducibility predicate for Strong Normalization. -/
def Comp : Nat → ITerm → Prop
  | 0, t => ∀ ρ : Nat → Nat, SN (irename ρ t)
  | n + 1, t =>
      Comp n t ∧
      ∀ (ρ : Nat → Nat) (u : ITerm) (m : Nat),
        Comp n u → Comp (min m n) (.app (cap (n + 1) (irename ρ t)) u m)

theorem comp_sn {n : Nat} {t : ITerm} (h : Comp n t) : SN t := by
  induction n with
  | zero =>
    rw [Comp] at h
    have h0 := h id
    rw [irename_id] at h0
    exact h0
  | succ n ih =>
    rw [Comp] at h
    exact ih h.1

theorem comp_mono {k n : Nat} (hkn : k ≤ n) {t : ITerm} (h : Comp n t) : Comp k t := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact h
  | succ n ih =>
    by_cases heq : k = n + 1
    · subst heq; exact h
    · rw [Comp] at h
      exact ih (by omega) h.1

theorem comp_irename {n : Nat} (ρ : Nat → Nat) {t : ITerm} (h : Comp n t) :
    Comp n (irename ρ t) := by
  induction n generalizing t with
  | zero =>
    rw [Comp] at h ⊢
    intro ρ'
    rw [irename_comp]
    exact h (fun x => ρ' (ρ x))
  | succ n ih =>
    rw [Comp] at h ⊢
    refine ⟨ih h.1, ?_⟩
    intro ρ' u m hu
    rw [irename_comp]
    exact h.2 (fun x => ρ' (ρ x)) u m hu

theorem comp_step (n : Nat) : ∀ {t t' : ITerm}, Comp n t → IStep t t' → Comp n t' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      intro t t' h hs
      rw [Comp] at h ⊢
      intro ρ
      exact sn_step (h ρ) (iStep_irename ρ hs)
    | succ n =>
      intro t t' h hs
      rw [Comp] at h ⊢
      exact ⟨ih n (Nat.lt_succ_self n) h.1 hs, fun ρ u m hu =>
        ih (min m n) (by omega) (h.2 ρ u m hu)
          (IStep.appL (iStep_cap (n + 1) (iStep_irename ρ hs)))⟩

theorem comp_cr3 (n : Nat) :
    ∀ {t : ITerm}, Neutral t → (∀ t', IStep t t' → Comp n t') → Comp n t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      intro t _ h
      rw [Comp]
      intro ρ
      apply SN.intro
      intro w hw
      let ⟨t', ht', hweq⟩ := iStep_irename_inv ρ hw
      subst hweq
      have h0 := h t' ht'
      rw [Comp] at h0
      exact h0 ρ
    | succ n =>
      intro t hneut h
      rw [Comp]
      refine ⟨ih n (Nat.lt_succ_self n) hneut
        (fun t' ht' => by have h' := h t' ht'; rw [Comp] at h'; exact h'.1), ?_⟩
      intro ρ u m hu
      have hsnU : SN u := comp_sn hu
      have haux : ∀ (u0 : ITerm), SN u0 → Comp n u0 →
          Comp (min m n) (.app (cap (n + 1) (irename ρ t)) u0 m) := by
        intro u0 hsn
        induction hsn with
        | @intro u0 _ ihu =>
          intro hu0
          refine ih (min m n) (by omega) trivial ?_
          intro w hw
          generalize hlhs : cap (n + 1) (irename ρ t) = L at hw
          cases hw with
          | beta_succ _ _ _ _ =>
            have hne : Neutral (cap (n + 1) (irename ρ t)) :=
              neutral_cap _ (neutral_irename _ hneut)
            rw [hlhs] at hne
            exact False.elim hne
          | beta_zero _ _ _ =>
            have hne : Neutral (cap (n + 1) (irename ρ t)) :=
              neutral_cap _ (neutral_irename _ hneut)
            rw [hlhs] at hne
            exact False.elim hne
          | app_bot _ _ =>
            have hne : Neutral (cap (n + 1) (irename ρ t)) :=
              neutral_cap _ (neutral_irename _ hneut)
            rw [hlhs] at hne
            exact False.elim hne
          | appL hs =>
            rw [← hlhs] at hs
            let ⟨s', hs', heq1⟩ := iStep_cap_inv (n + 1) hs
            let ⟨t', ht', heq2⟩ := iStep_irename_inv ρ hs'
            subst heq1
            subst heq2
            have h' := h t' ht'
            rw [Comp] at h'
            exact h'.2 ρ u0 m hu0
          | appR hs =>
            rw [← hlhs]
            exact ihu _ hs (comp_step n hu0 hs)
      exact haux u hsnU hu

theorem comp_bot (n : Nat) : Comp n .bot := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Comp]
      intro _
      exact sn_bot
    | succ n =>
      rw [Comp]
      refine ⟨ih n (Nat.lt_succ_self n), ?_⟩
      intro _ u m hu
      have hsnU : SN u := comp_sn hu
      have haux : ∀ (u0 : ITerm), SN u0 → Comp n u0 → Comp (min m n) (.app .bot u0 m) := by
        intro u0 hsn
        induction hsn with
        | @intro u0 _ ihu =>
          intro hu0
          refine comp_cr3 (min m n) trivial ?_
          intro w hw
          cases hw with
          | app_bot _ _ => exact ih (min m n) (by omega)
          | appL hs => cases hs
          | appR hs => exact ihu _ hs (comp_step n hu0 hs)
      exact haux u hsnU hu

theorem comp_var (n x k : Nat) : Comp n (.var x k) :=
  comp_cr3 n trivial (fun _ hs => by cases hs)

theorem comp_cap (n k : Nat) : ∀ {t : ITerm}, n ≤ k → Comp n t → Comp n (cap k t) := by
  induction n with
  | zero =>
    intro t _ h
    rw [Comp] at h ⊢
    intro ρ
    rw [irename_cap]
    exact sn_cap k (h ρ)
  | succ n ih =>
    intro t hnk h
    rw [Comp] at h ⊢
    refine ⟨ih (by omega) h.1, ?_⟩
    intro ρ u m hu
    rw [irename_cap, cap_cap, Nat.min_eq_left hnk]
    exact h.2 ρ u m hu

theorem comp_cap_zero (n : Nat) {t : ITerm} (h : SN t) : Comp n (cap 0 t) := by
  induction n with
  | zero =>
    rw [Comp]
    intro ρ
    rw [irename_cap]
    exact sn_cap 0 (sn_irename ρ h)
  | succ n ih =>
    rw [Comp]
    refine ⟨ih, ?_⟩
    intro ρ u m hu
    have hsnT : SN (irename ρ t) := sn_irename ρ h
    have hsnU : SN u := comp_sn hu
    have haux : ∀ (a : ITerm), SN a → ∀ (b : ITerm), SN b →
        Comp (min m n) (.app (cap 0 a) b m) := by
      intro a hsnA
      induction hsnA with
      | @intro a _ iha =>
        intro b hsnB
        induction hsnB with
        | @intro b hstepB ihb =>
          refine comp_cr3 (min m n) trivial ?_
          intro w hw
          generalize hlhs : cap 0 a = L at hw
          cases hw with
          | beta_succ _ _ _ _ =>
            cases a <;> simp [cap] at hlhs
          | beta_zero _ _ _ => exact comp_bot (min m n)
          | app_bot _ _ => exact comp_bot (min m n)
          | appL hs =>
            rw [← hlhs] at hs
            let ⟨a', ha', heq⟩ := iStep_cap_inv 0 hs
            subst heq
            exact iha a' ha' b (SN.intro hstepB)
          | appR hs =>
            rw [← hlhs]
            exact ihb _ hs
    rw [irename_cap, cap_cap, Nat.min_eq_right (Nat.zero_le _)]
    exact haux (irename ρ t) hsnT u hsnU

theorem comp_cap_lift : ∀ (k n : Nat) {t : ITerm}, Comp k (cap k t) → Comp n (cap k t) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    intro n t h
    induction n with
    | zero => exact comp_mono (Nat.zero_le k) h
    | succ n ihn =>
      by_cases hle : n + 1 ≤ k
      · exact comp_mono hle h
      · rw [Comp]
        refine ⟨ihn, ?_⟩
        intro ρ u m hu
        have hmink : min (n + 1) k = k := Nat.min_eq_right (by omega)
        rw [irename_cap, cap_cap, hmink]
        cases k with
        | zero =>
          have hsn0 : SN (cap 0 (irename ρ t)) := by
            have h0 := h
            rw [Comp] at h0
            have h0' := h0 ρ
            rw [irename_cap] at h0'
            exact h0'
          have hsnU : SN u := comp_sn hu
          have haux : ∀ (a : ITerm), SN (cap 0 a) → ∀ (b : ITerm), SN b →
              Comp (min m n) (.app (cap 0 a) b m) := by
            intro a hsnA
            generalize ha_eq : cap 0 a = ca at hsnA
            induction hsnA generalizing a with
            | @intro _ _ iha =>
              intro b hsnB
              induction hsnB with
              | @intro b hstepB ihb =>
                refine comp_cr3 (min m n) trivial ?_
                intro w hw
                cases hw with
                | beta_succ _ _ _ _ =>
                  cases a <;> simp [cap] at ha_eq
                | beta_zero _ _ _ => exact comp_bot (min m n)
                | app_bot _ _ => exact comp_bot (min m n)
                | appL hs =>
                  rw [← ha_eq] at hs
                  let ⟨a', ha', heq⟩ := iStep_cap_inv 0 hs
                  subst heq
                  exact iha (cap 0 a') (by rw [← ha_eq]; exact hs) a' rfl b (SN.intro hstepB)
                | appR hs => exact ihb _ hs
          exact haux (irename ρ t) hsn0 u hsnU
        | succ k' =>
          have hk'n : k' ≤ n := by omega
          have hsnC : SN (cap (k' + 1) (irename ρ t)) := by
            have hr := comp_irename ρ h
            rw [irename_cap] at hr
            exact comp_sn hr
          have hsnU : SN u := comp_sn hu
          have haux : ∀ (a : ITerm), SN (cap (k' + 1) a) → Comp (k' + 1) (cap (k' + 1) a) →
              ∀ (b : ITerm), SN b → Comp n b → Comp (min m n) (.app (cap (k' + 1) a) b m) := by
            intro a hsnA
            generalize ha_eq : cap (k' + 1) a = ca at hsnA
            induction hsnA generalizing a with
            | @intro _ _ iha =>
              intro hcompA b hsnB
              induction hsnB with
              | @intro b hstepB ihb =>
                intro hcompB
                refine comp_cr3 (min m n) trivial ?_
                intro w hw
                cases hw with
                | beta_succ body _ r _ =>
                  have hrle : r ≤ k' := by
                    cases a with
                    | abs _ j =>
                      simp only [cap, ITerm.abs.injEq] at ha_eq
                      omega
                    | var _ _ => simp [cap] at ha_eq
                    | app _ _ _ => simp [cap] at ha_eq
                    | bot => simp [cap] at ha_eq
                  have hb_k' : Comp k' b := comp_mono hk'n hcompB
                  have happ_k' : Comp (min m k') (.app (.abs body (r + 1)) b m) := by
                    have hA' := hcompA
                    rw [Comp] at hA'
                    have h2 := hA'.2 id b m hb_k'
                    rw [irename_id] at h2
                    simp only [cap, Nat.min_eq_right (by omega : r + 1 ≤ k' + 1)] at h2
                    exact h2
                  have hred_k' : Comp (min m k') (cap (min m r) (isubst 0 (cap r b) body)) :=
                    comp_step (min m k') happ_k' (IStep.beta_succ body b r m)
                  have hmin_le : min m r ≤ min m k' := by omega
                  have hred_mr : Comp (min m r) (cap (min m r) (isubst 0 (cap r b) body)) :=
                    comp_mono hmin_le hred_k'
                  exact ihk (min m r) (by omega) (min m n) hred_mr
                | beta_zero _ _ _ => exact comp_bot (min m n)
                | app_bot _ _ => exact comp_bot (min m n)
                | appL hs =>
                  rw [← ha_eq] at hs
                  let ⟨a', ha', heq⟩ := iStep_cap_inv (k' + 1) hs
                  subst heq
                  exact iha (cap (k' + 1) a') (by rw [← ha_eq]; exact hs) a' rfl
                    (comp_step (k' + 1) hcompA (by rw [← ha_eq]; exact hs)) b
                    (SN.intro hstepB) hcompB
                | appR hs =>
                  exact ihb _ hs (comp_step n hcompB hs)
          have hcomp_ren : Comp (k' + 1) (cap (k' + 1) (irename ρ t)) := by
            rw [← irename_cap]; exact comp_irename ρ h
          exact haux (irename ρ t) hsnC hcomp_ren u hsnU hu

def AllComp (t : ITerm) : Prop := ∀ n : Nat, Comp n t

theorem allComp_cap (k : Nat) {t : ITerm} (h : AllComp t) : AllComp (cap k t) :=
  fun n => comp_cap_lift k n (comp_cap k k (Nat.le_refl k) (h k))

theorem allComp_irename (ρ : Nat → Nat) {t : ITerm} (h : AllComp t) : AllComp (irename ρ t) :=
  fun n => comp_irename ρ (h n)

theorem allComp_step {t t' : ITerm} (h : AllComp t) (hs : IStep t t') : AllComp t' :=
  fun n => comp_step n (h n) hs

theorem allComp_app (m : Nat) {a b : ITerm} (ha : AllComp a) (hb : AllComp b) :
    AllComp (.app a b m) := by
  intro n
  have hsnA : SN a := comp_sn (ha 0)
  have hsnB : SN b := comp_sn (hb 0)
  have haux : ∀ (x : ITerm), SN x → AllComp x → ∀ (y : ITerm), SN y → AllComp y →
      Comp n (.app x y m) := by
    intro x hsnX
    induction hsnX with
    | @intro x _ ihx =>
      intro hx y hsnY
      induction hsnY with
      | @intro y hstepY ihy =>
        intro hy
        refine comp_cr3 n trivial ?_
        intro w hw
        cases hw with
        | beta_succ body _ r _ =>
          have hstep : IStep (.app (.abs body (r + 1)) y m)
              (cap (min m r) (isubst 0 (cap r y) body)) :=
            IStep.beta_succ body y r m
          have hx_r1 : Comp (r + 1) (.abs body (r + 1)) := hx (r + 1)
          rw [Comp] at hx_r1
          have happ_r : Comp (min m r) (.app (.abs body (r + 1)) y m) := by
            have h2 := hx_r1.2 id y m (hy r)
            rw [irename_id] at h2
            simp only [cap, Nat.min_self] at h2
            exact h2
          have hred_r : Comp (min m r) (cap (min m r) (isubst 0 (cap r y) body)) :=
            comp_step (min m r) happ_r hstep
          exact comp_cap_lift (min m r) n hred_r
        | beta_zero _ _ _ => exact comp_bot n
        | app_bot _ _ => exact comp_bot n
        | appL hs => exact ihx _ hs (allComp_step hx hs) y (SN.intro hstepY) hy
        | appR hs => exact ihy _ hs (allComp_step hy hs)
  exact haux a hsnA ha b hsnB hb

theorem allComp_abs (m : Nat) {B : ITerm} (hBsn : SN B)
    (hBsub : ∀ (ρ : Nat → Nat) (s : ITerm), AllComp s →
      AllComp (isubst 0 s (irename (rlift ρ) B))) :
    AllComp (.abs B m) := by
  intro n
  induction n with
  | zero =>
    rw [Comp]
    intro ρ
    exact sn_abs m (sn_irename (rlift ρ) hBsn)
  | succ n ihn =>
    rw [Comp]
    refine ⟨ihn, ?_⟩
    intro ρ u k hu
    have hsnB : SN (irename (rlift ρ) B) := sn_irename (rlift ρ) hBsn
    have hsnU : SN u := comp_sn hu
    have haux : ∀ (B0 : ITerm), SN B0 →
        (∀ s, AllComp s → AllComp (isubst 0 s B0)) →
        ∀ (u0 : ITerm), SN u0 → Comp n u0 →
        Comp (min k n) (.app (.abs B0 (min (n + 1) m)) u0 k) := by
      intro B0 hsn0
      induction hsn0 with
      | @intro B0 _ ihB =>
        intro hsub0 u0 hsnU0
        induction hsnU0 with
        | @intro u0 hstepU0 ihU =>
          intro hu0
          refine comp_cr3 (min k n) trivial ?_
          intro w hw
          generalize hm_eq : min (n + 1) m = mn at hw
          cases hw with
          | beta_succ _ _ r _ =>
            have hrle : r ≤ n := by omega
            have hu_all : AllComp (cap r u0) :=
              fun j => comp_cap_lift r j (comp_cap r r (Nat.le_refl r) (comp_mono hrle hu0))
            have hres : AllComp (isubst 0 (cap r u0) B0) := hsub0 (cap r u0) hu_all
            exact allComp_cap (min k r) hres (min k n)
          | beta_zero _ _ _ => exact comp_bot (min k n)
          | appL hs =>
            cases hs with
            | abs_bot _ =>
              have hbot := comp_bot (n + 1)
              rw [Comp] at hbot
              have h2 := hbot.2 id u0 k hu0
              exact h2
            | abs hsB =>
              rw [← hm_eq]
              exact ihB _ hsB
                (fun s hsAll => allComp_step (hsub0 s hsAll) (iStep_isubst_left 0 s hsB))
                u0 (SN.intro hstepU0) hu0
          | appR hs =>
            rw [← hm_eq]
            exact ihU _ hs (comp_step n hu0 hs)
    simp only [irename, cap]
    exact haux (irename (rlift ρ) B) hsnB (fun s hs => hBsub ρ s hs) u hsnU hu

def GoodEnv (σ : Nat → Sum Nat ITerm) : Prop :=
  ∀ i : Nat, match σ i with | .inl _ => True | .inr s => AllComp s

theorem goodEnv_ilift {σ : Nat → Sum Nat ITerm} (h : GoodEnv σ) : GoodEnv (ilift σ) := by
  intro i
  cases i with
  | zero => trivial
  | succ m =>
    simp only [ilift]
    have hm := h m
    cases hσ : σ m with
    | inl _ => trivial
    | inr s =>
      rw [hσ] at hm
      exact allComp_irename (· + 1) hm

theorem goodEnv_icons {s : ITerm} {σ : Nat → Sum Nat ITerm} (hs : AllComp s) (hσ : GoodEnv σ) :
    GoodEnv (icons s σ) := by
  intro i
  cases i with
  | zero => exact hs
  | succ m => exact hσ m

theorem goodEnv_ren (ρ : Nat → Nat) {σ : Nat → Sum Nat ITerm} (hσ : GoodEnv σ) :
    GoodEnv (fun n => match σ n with | .inl m => .inl (ρ m) | .inr s => .inr (irename ρ s)) := by
  intro i
  dsimp only
  have hi := hσ i
  cases h : σ i with
  | inl _ => trivial
  | inr s =>
    rw [h] at hi
    exact allComp_irename ρ hi

theorem main_comp (t : ITerm) :
    ∀ (σ : Nat → Sum Nat ITerm), GoodEnv σ → AllComp (isubstSim σ t) := by
  induction t with
  | bot => intro _ _; exact comp_bot
  | var n k =>
    intro σ hσ
    simp only [isubstSim]
    have hn := hσ n
    cases h : σ n with
    | inl m => exact fun j => comp_var j m k
    | inr s =>
      rw [h] at hn
      exact allComp_cap k hn
  | app t1 t2 m ih1 ih2 =>
    intro σ hσ
    exact allComp_app m (ih1 σ hσ) (ih2 σ hσ)
  | abs b m ihb =>
    intro σ hσ
    simp only [isubstSim]
    have hBsn : SN (isubstSim (ilift σ) b) := comp_sn (ihb (ilift σ) (goodEnv_ilift hσ) 0)
    refine allComp_abs m hBsn ?_
    intro ρ s hs
    rw [irename_isubstSim (rlift ρ) (ilift σ) b]
    have hfun :
        (fun n => match ilift σ n with
          | .inl r => .inl (rlift ρ r)
          | .inr u => .inr (irename (rlift ρ) u)) =
        ilift (fun n => match σ n with | .inl r => .inl (ρ r) | .inr u => .inr (irename ρ u)) := by
      funext n
      cases n with
      | zero => rfl
      | succ j =>
        simp only [ilift]
        cases σ j with
        | inl r => rfl
        | inr u =>
          dsimp only
          rw [irename_comp, irename_comp]
          rfl
    rw [hfun, isubst_zero_isubstSim_ilift]
    exact ihb _ (goodEnv_icons hs (goodEnv_ren ρ hσ))

/-- Every numeric-indexed lambda-term is strongly normalizing under IStep. -/
theorem iterm_sn (t : ITerm) : SN t := by
  have h := main_comp t (fun n => .inl n) (fun _ => trivial) 0
  rw [isubstSim_id] at h
  exact comp_sn h

/-- Local confluence of IStep. -/
theorem iStep_local_confluent {t u1 u2 : ITerm} (h1 : IStep t u1) (h2 : IStep t u2) :
    ∃ w, IRed u1 w ∧ IRed u2 w := by
  induction h1 generalizing u2 with
  | beta_succ b a k m =>
    cases h2 with
    | beta_succ _ _ _ _ => exact ⟨_, IRed.refl _, IRed.refl _⟩
    | appL hs =>
      cases hs with
      | abs_bot _ =>
        exact ⟨.bot, IRed.refl .bot, iRed_single (IStep.app_bot a m)⟩
      | abs hsB =>
        exact ⟨cap (min m k) (isubst 0 (cap k a) _),
               iRed_single (iStep_cap (min m k) (iStep_isubst_left 0 (cap k a) hsB)),
               iRed_single (IStep.beta_succ _ a k m)⟩
    | appR hs =>
      exact ⟨cap (min m k) (isubst 0 (cap k _) b),
             iRed_cap (min m k) (iRed_isubst_right 0 (iRed_single (iStep_cap k hs)) b),
             iRed_single (IStep.beta_succ b _ k m)⟩
  | beta_zero b a m =>
    cases h2 with
    | beta_zero _ _ _ => exact ⟨.bot, IRed.refl .bot, IRed.refl .bot⟩
    | appL hs =>
      cases hs with
      | abs_bot _ => exact ⟨.bot, IRed.refl .bot, iRed_single (IStep.app_bot a m)⟩
      | abs _ => exact ⟨.bot, IRed.refl .bot, iRed_single (IStep.beta_zero _ a m)⟩
    | appR _ => exact ⟨.bot, IRed.refl .bot, iRed_single (IStep.beta_zero b _ m)⟩
  | app_bot a m =>
    cases h2 with
    | app_bot _ _ => exact ⟨.bot, IRed.refl .bot, IRed.refl .bot⟩
    | appL hs => cases hs
    | appR _ => exact ⟨.bot, IRed.refl .bot, iRed_single (IStep.app_bot _ m)⟩
  | abs_bot m =>
    cases h2 with
    | abs_bot _ => exact ⟨.bot, IRed.refl .bot, IRed.refl .bot⟩
    | abs hs => cases hs
  | @appL _ _ a m hs1 ih =>
    cases h2 with
    | beta_succ b _ k _ =>
      cases hs1 with
      | abs_bot _ => exact ⟨.bot, iRed_single (IStep.app_bot a m), IRed.refl .bot⟩
      | abs hsB =>
        exact ⟨cap (min m k) (isubst 0 (cap k a) _),
               iRed_single (IStep.beta_succ _ a k m),
               iRed_single (iStep_cap (min m k) (iStep_isubst_left 0 (cap k a) hsB))⟩
    | beta_zero b _ _ =>
      cases hs1 with
      | abs_bot _ => exact ⟨.bot, iRed_single (IStep.app_bot a m), IRed.refl .bot⟩
      | abs _ => exact ⟨.bot, iRed_single (IStep.beta_zero _ a m), IRed.refl .bot⟩
    | app_bot _ _ => cases hs1
    | appL hs2 =>
      let ⟨w, hw1, hw2⟩ := ih hs2
      exact ⟨.app w a m, iRed_appL hw1, iRed_appL hw2⟩
    | appR hs2 =>
      exact ⟨.app _ _ m, iRed_single (IStep.appR hs2), iRed_single (IStep.appL hs1)⟩
  | @appR _ _ _ m hs1 ih =>
    cases h2 with
    | beta_succ b _ k _ =>
      exact ⟨cap (min m k) (isubst 0 (cap k _) b),
             iRed_single (IStep.beta_succ b _ k m),
             iRed_cap (min m k) (iRed_isubst_right 0 (iRed_single (iStep_cap k hs1)) b)⟩
    | beta_zero b _ _ => exact ⟨.bot, iRed_single (IStep.beta_zero b _ m), IRed.refl .bot⟩
    | app_bot _ _ => exact ⟨.bot, iRed_single (IStep.app_bot _ m), IRed.refl .bot⟩
    | appL hs2 => exact ⟨.app _ _ m, iRed_single (IStep.appL hs2), iRed_single (IStep.appR hs1)⟩
    | appR hs2 =>
      let ⟨w, hw1, hw2⟩ := ih hs2
      exact ⟨.app _ w m, iRed_appR hw1, iRed_appR hw2⟩
  | @abs _ _ m hs1 ih =>
    cases h2 with
    | abs_bot _ => cases hs1
    | abs hs2 =>
      let ⟨w, hw1, hw2⟩ := ih hs2
      exact ⟨.abs w m, iRed_abs hw1, iRed_abs hw2⟩

/-- Newman's Lemma: SN + Local Confluence yields full Confluence of IRed. -/
theorem iRed_confluent {t u1 u2 : ITerm} (h1 : IRed t u1) (h2 : IRed t u2) :
    ∃ w, IRed u1 w ∧ IRed u2 w := by
  have hsn : SN t := iterm_sn t
  induction hsn generalizing u1 u2 with
  | @intro t _ ih =>
    cases h1 with
    | refl _ => exact ⟨u2, h2, IRed.refl u2⟩
    | @step _ a1 _ hsa1 ha1u1 =>
      cases h2 with
      | refl _ => exact ⟨u1, IRed.refl u1, IRed.step hsa1 ha1u1⟩
      | @step _ a2 _ hsa2 ha2u2 =>
        let ⟨b, ha1b, ha2b⟩ := iStep_local_confluent hsa1 hsa2
        let ⟨c1, hu1c1, hbc1⟩ := ih a1 hsa1 ha1u1 ha1b
        let ⟨c2, hbc2, hu2c2⟩ := ih a2 hsa2 ha2b ha2u2
        let ⟨d, hc1d, hc2d⟩ := ih a1 hsa1 (iRed_trans ha1b hbc1) (iRed_trans ha1b hbc2)
        exact ⟨d, iRed_trans hu1c1 hc1d, iRed_trans hu2c2 hc2d⟩

def IsINF (t : ITerm) : Prop := ∀ t', ¬ IStep t t'

theorem exists_inf (t : ITerm) : ∃ nf, IRed t nf ∧ IsINF nf := by
  have hsn : SN t := iterm_sn t
  induction hsn with
  | @intro t _ ih =>
    by_cases h : ∃ t', IStep t t'
    · let ⟨t', ht'⟩ := h
      let ⟨nf, hred, hnf⟩ := ih t' ht'
      exact ⟨nf, IRed.step ht' hred, hnf⟩
    · refine ⟨t, IRed.refl t, ?_⟩
      intro t' ht'
      exact h ⟨t', ht'⟩

theorem iRed_of_inf {t u : ITerm} (hnf : IsINF t) (h : IRed t u) : t = u := by
  cases h with
  | refl _ => rfl
  | step hs _ => exact False.elim (hnf _ hs)

/-! Part 5: Lifting, OTerm, Direct Approximants, and the Approximation Theorem -/

def labelAll (m : Nat) : Term → ITerm
  | .var n => .var n m
  | .app t u => .app (labelAll m t) (labelAll m u) m
  | .abs b => .abs (labelAll m b) m

def MinLab (m : Nat) : ITerm → Prop
  | .var _ k => m ≤ k
  | .app t u k => m ≤ k ∧ MinLab m t ∧ MinLab m u
  | .abs b k => m ≤ k ∧ MinLab m b
  | .bot => False

def erasePure : ITerm → Term
  | .var n _ => .var n
  | .app t u _ => .app (erasePure t) (erasePure u)
  | .abs b _ => .abs (erasePure b)
  | .bot => .var 0

theorem minLab_labelAll (m : Nat) (t : Term) : MinLab m (labelAll m t) := by
  induction t with
  | var _ => exact Nat.le_refl m
  | app _ _ iht ihu => exact ⟨Nat.le_refl m, iht, ihu⟩
  | abs _ ihb => exact ⟨Nat.le_refl m, ihb⟩

theorem erasePure_labelAll (m : Nat) (t : Term) : erasePure (labelAll m t) = t := by
  induction t with
  | var _ => rfl
  | app _ _ iht ihu => simp [labelAll, erasePure, iht, ihu]
  | abs _ ihb => simp [labelAll, erasePure, ihb]

theorem minLab_mono {m1 m2 : Nat} (h : m1 ≤ m2) {t : ITerm} (ht : MinLab m2 t) : MinLab m1 t := by
  induction t with
  | var _ k => exact Nat.le_trans h ht
  | app _ _ _ iht ihu => exact ⟨Nat.le_trans h ht.1, iht ht.2.1, ihu ht.2.2⟩
  | abs _ _ ihb => exact ⟨Nat.le_trans h ht.1, ihb ht.2⟩
  | bot => exact False.elim ht

theorem minLab_cap {m k : Nat} (hmk : m ≤ k) {t : ITerm} (ht : MinLab m t) :
    MinLab m (cap k t) := by
  cases t with
  | var _ j => exact Nat.le_min.mpr ⟨hmk, ht⟩
  | app _ _ j => exact ⟨Nat.le_min.mpr ⟨hmk, ht.1⟩, ht.2.1, ht.2.2⟩
  | abs _ j => exact ⟨Nat.le_min.mpr ⟨hmk, ht.1⟩, ht.2⟩
  | bot => exact False.elim ht

theorem erasePure_cap (k : Nat) (t : ITerm) : erasePure (cap k t) = erasePure t := by
  cases t <;> rfl

theorem minLab_irename (ρ : Nat → Nat) {m : Nat} {t : ITerm} (ht : MinLab m t) :
    MinLab m (irename ρ t) := by
  induction t generalizing ρ with
  | var _ _ => exact ht
  | app _ _ _ iht ihu => exact ⟨ht.1, iht ρ ht.2.1, ihu ρ ht.2.2⟩
  | abs _ _ ihb => exact ⟨ht.1, ihb (rlift ρ) ht.2⟩
  | bot => exact False.elim ht

theorem erasePure_ishiftUp (d c : Nat) (t : ITerm) (ht : MinLab 0 t) :
    erasePure (ishiftUp d c t) = shiftUp d c (erasePure t) := by
  induction t generalizing c with
  | var n _ =>
    simp only [ishiftUp, irename, erasePure, shiftUp]
    split <;> rfl
  | app t u _ iht ihu =>
    simp only [ishiftUp, irename, erasePure, shiftUp]
    have h1 := iht c ht.2.1
    have h2 := ihu c ht.2.2
    simp only [ishiftUp] at h1 h2
    rw [h1, h2]
  | abs b _ ihb =>
    simp only [ishiftUp, irename, erasePure, shiftUp, ishiftUp_succ_eq]
    have hb := ihb (c + 1) ht.2
    simp only [ishiftUp] at hb
    exact congrArg Term.abs hb
  | bot => exact False.elim ht

theorem minLab_isubst {m : Nat} (j : Nat) {s t : ITerm} (hs : MinLab m s) (ht : MinLab m t) :
    MinLab m (isubst j s t) := by
  induction t generalizing j with
  | var n k =>
    simp only [isubst]
    split
    · exact ht
    · split
      · exact minLab_cap ht (minLab_irename _ hs)
      · exact ht
  | app _ _ _ iht ihu => exact ⟨ht.1, iht j ht.2.1, ihu j ht.2.2⟩
  | abs _ _ ihb => exact ⟨ht.1, ihb (j + 1) ht.2⟩
  | bot => exact False.elim ht

theorem erasePure_isubst (j : Nat) {s t : ITerm} (hs : MinLab 0 s) (ht : MinLab 0 t) :
    erasePure (isubst j s t) = subst j (erasePure s) (erasePure t) := by
  induction t generalizing j with
  | var n k =>
    simp only [isubst, erasePure, subst]
    split
    · rfl
    · split
      · rw [erasePure_cap, erasePure_ishiftUp j 0 s hs]
      · rfl
  | app _ _ _ iht ihu => simp only [isubst, erasePure, subst, iht j ht.2.1, ihu j ht.2.2]
  | abs _ _ ihb => simp only [isubst, erasePure, subst, ihb (j + 1) ht.2]
  | bot => exact False.elim ht

theorem lift_betaStep {m : Nat} {t : ITerm} {u : Term}
    (hmin : MinLab (m + 1) t) (hstep : BetaStep (erasePure t) u) :
    ∃ t', IStep t t' ∧ MinLab m t' ∧ erasePure t' = u := by
  generalize heq : erasePure t = e at hstep
  induction hstep generalizing t with
  | beta b a =>
    cases t with
    | var _ _ => cases heq
    | bot => exact False.elim hmin
    | abs _ _ => cases heq
    | app t1 t2 k =>
      simp only [erasePure, Term.app.injEq] at heq
      let ⟨h1, h2⟩ := heq
      subst h2
      cases t1 with
      | var _ _ => cases h1
      | bot => exact False.elim hmin.2.1
      | app _ _ _ => cases h1
      | abs b0 j =>
        simp only [erasePure, Term.abs.injEq] at h1
        subst h1
        have hj : m + 1 ≤ j := hmin.2.1.1
        cases j with
        | zero => omega
        | succ j' =>
          have hmj' : m ≤ j' := by omega
          have hk : m + 1 ≤ k := hmin.1
          have hmk : m ≤ k := by omega
          refine ⟨cap (min k j') (isubst 0 (cap j' t2) b0), IStep.beta_succ b0 t2 j' k, ?_, ?_⟩
          · exact minLab_cap (Nat.le_min.mpr ⟨hmk, hmj'⟩)
              (minLab_isubst 0 (minLab_cap hmj' (minLab_mono (by omega) hmin.2.2))
                (minLab_mono (by omega) hmin.2.1.2))
          · rw [erasePure_cap, erasePure_isubst 0
              (minLab_cap (Nat.zero_le j') (minLab_mono (Nat.zero_le _) hmin.2.2))
              (minLab_mono (Nat.zero_le _) hmin.2.1.2), erasePure_cap]
  | appL _ ih =>
    cases t with
    | var _ _ => cases heq
    | bot => exact False.elim hmin
    | abs _ _ => cases heq
    | app t1 t2 k =>
      simp only [erasePure, Term.app.injEq] at heq
      let ⟨h1, h2⟩ := heq
      subst h2
      let ⟨t1', ht1', hmin1', he1'⟩ := ih hmin.2.1 h1
      have hk : m + 1 ≤ k := hmin.1
      exact ⟨.app t1' t2 k, IStep.appL ht1', ⟨by omega, hmin1', minLab_mono (by omega) hmin.2.2⟩,
             by simp [erasePure, he1']⟩
  | appR _ ih =>
    cases t with
    | var _ _ => cases heq
    | bot => exact False.elim hmin
    | abs _ _ => cases heq
    | app t1 t2 k =>
      simp only [erasePure, Term.app.injEq] at heq
      let ⟨h1, h2⟩ := heq
      subst h1
      let ⟨t2', ht2', hmin2', he2'⟩ := ih hmin.2.2 h2
      have hk : m + 1 ≤ k := hmin.1
      exact ⟨.app t1 t2' k, IStep.appR ht2', ⟨by omega, minLab_mono (by omega) hmin.2.1, hmin2'⟩,
             by simp [erasePure, he2']⟩
  | abs _ ih =>
    cases t with
    | var _ _ => cases heq
    | bot => exact False.elim hmin
    | app _ _ _ => cases heq
    | abs b0 k =>
      simp only [erasePure, Term.abs.injEq] at heq
      let ⟨b0', hb0', hminb', heb'⟩ := ih hmin.2 heq
      have hk : m + 1 ≤ k := hmin.1
      exact ⟨.abs b0' k, IStep.abs hb0', ⟨by omega, hminb'⟩, by simp [erasePure, heb']⟩

theorem lift_betaRed {M N : Term} (h : BetaRed M N) :
    ∃ (r : Nat) (t' : ITerm), IRed (labelAll r M) t' ∧ MinLab 0 t' ∧ erasePure t' = N := by
  have hgen : ∀ (k : Nat) (A B : Term), BetaRed A B →
      ∃ (r : Nat), ∀ (t : ITerm), MinLab (r + k) t → erasePure t = A →
        ∃ t', IRed t t' ∧ MinLab k t' ∧ erasePure t' = B := by
    intro k A B hred
    induction hred with
    | refl A =>
      refine ⟨0, fun t hmin he => ⟨t, IRed.refl t, by simpa using hmin, he⟩⟩
    | @step A C B hs _ ih =>
      let ⟨r, hr⟩ := ih
      refine ⟨r + 1, fun t hmin he => ?_⟩
      have hmin' : MinLab ((r + k) + 1) t := by
        have : r + 1 + k = (r + k) + 1 := by omega
        rw [this] at hmin; exact hmin
      rw [← he] at hs
      let ⟨t1, ht1, hmin1, he1⟩ := lift_betaStep hmin' hs
      let ⟨t', ht', hmin', he'⟩ := hr t1 hmin1 he1
      exact ⟨t', IRed.step ht1 ht', hmin', he'⟩
  let ⟨r, hr⟩ := hgen 0 M N h
  have hmin0 : MinLab (r + 0) (labelAll r M) := by simpa using minLab_labelAll r M
  let ⟨t', ht', hmin', he'⟩ := hr (labelAll r M) hmin0 (erasePure_labelAll r M)
  exact ⟨r, t', ht', hmin', he'⟩

theorem isINF_of_minLab_betaNF {t : ITerm} (hmin : MinLab 0 t) (hnf : IsBetaNF (erasePure t)) :
    IsINF t := by
  intro t' hs
  induction hs with
  | beta_succ b u k m =>
    exact hnf _ (BetaStep.beta (erasePure b) (erasePure u))
  | beta_zero b u m =>
    exact hnf _ (BetaStep.beta (erasePure b) (erasePure u))
  | app_bot _ _ => exact hmin.2.1
  | abs_bot _ => exact hmin.2
  | appL _ ih => exact ih hmin.2.1 (fun x hx => hnf _ (BetaStep.appL hx))
  | appR _ ih => exact ih hmin.2.2 (fun x hx => hnf _ (BetaStep.appR hx))
  | abs _ ih => exact ih hmin.2 (fun x hx => hnf _ (BetaStep.abs hx))

/-- Lambda-Omega terms and the syntactic bot-preorder LeO. -/
inductive OTerm where
  | var (n : Nat)
  | app (t u : OTerm)
  | abs (body : OTerm)
  | bot
  deriving DecidableEq

def ofTerm : Term → OTerm
  | .var n => .var n
  | .app t u => .app (ofTerm t) (ofTerm u)
  | .abs b => .abs (ofTerm b)

def eraseO : ITerm → OTerm
  | .var n _ => .var n
  | .app t u _ => .app (eraseO t) (eraseO u)
  | .abs b _ => .abs (eraseO b)
  | .bot => .bot

inductive LeO : OTerm → OTerm → Prop where
  | bot (t : OTerm) : LeO .bot t
  | var (n : Nat) : LeO (.var n) (.var n)
  | app {t t' u u' : OTerm} : LeO t t' → LeO u u' → LeO (.app t u) (.app t' u')
  | abs {b b' : OTerm} : LeO b b' → LeO (.abs b) (.abs b')

theorem leO_refl (t : OTerm) : LeO t t := by
  induction t with
  | var n => exact LeO.var n
  | app _ _ iht ihu => exact LeO.app iht ihu
  | abs _ ihb => exact LeO.abs ihb
  | bot => exact LeO.bot .bot

theorem leO_trans {a b c : OTerm} (h1 : LeO a b) (h2 : LeO b c) : LeO a c := by
  induction h1 generalizing c with
  | bot _ => exact LeO.bot c
  | var n => exact h2
  | app _ _ iht ihu =>
    cases h2 with
    | app h2t h2u => exact LeO.app (iht h2t) (ihu h2u)
  | abs _ ihb =>
    cases h2 with
    | abs h2b => exact LeO.abs (ihb h2b)

theorem eraseO_cap (k : Nat) (t : ITerm) : eraseO (cap k t) = eraseO t := by
  cases t <;> rfl

theorem eraseO_labelAll (m : Nat) (t : Term) : eraseO (labelAll m t) = ofTerm t := by
  induction t with
  | var _ => rfl
  | app _ _ iht ihu => simp [labelAll, eraseO, ofTerm, iht, ihu]
  | abs _ ihb => simp [labelAll, eraseO, ofTerm, ihb]

theorem eraseO_of_minLab {t : ITerm} (h : MinLab 0 t) : eraseO t = ofTerm (erasePure t) := by
  induction t with
  | var _ _ => rfl
  | app _ _ _ iht ihu => simp [eraseO, erasePure, ofTerm, iht h.2.1, ihu h.2.2]
  | abs _ _ ihb => simp [eraseO, erasePure, ofTerm, ihb h.2]
  | bot => exact False.elim h

theorem ofTerm_eq_of_leO {a b : Term} (h : LeO (ofTerm a) (ofTerm b)) : a = b := by
  induction a generalizing b with
  | var n =>
    cases b with
    | var m => cases h; rfl
    | app _ _ => cases h
    | abs _ => cases h
  | app a1 a2 ih1 ih2 =>
    cases b with
    | var _ => cases h
    | abs _ => cases h
    | app b1 b2 =>
      cases h with
      | app h1 h2 => rw [ih1 h1, ih2 h2]
  | abs a0 iha =>
    cases b with
    | var _ => cases h
    | app _ _ => cases h
    | abs b0 =>
      cases h with
      | abs h0 => exact congrArg Term.abs (iha h0)

theorem leO_ishiftUp (d c : Nat) {t : ITerm} {P : Term} (h : LeO (eraseO t) (ofTerm P)) :
    LeO (eraseO (ishiftUp d c t)) (ofTerm (shiftUp d c P)) := by
  induction t generalizing c P with
  | bot => exact LeO.bot _
  | var n _ =>
    cases P with
    | var m =>
      cases h
      simp only [ishiftUp, irename, eraseO, shiftUp]
      split <;> exact LeO.var _
    | app _ _ => cases h
    | abs _ => cases h
  | app t1 t2 _ ih1 ih2 =>
    cases P with
    | var _ => cases h
    | abs _ => cases h
    | app P1 P2 =>
      cases h with
      | app h1 h2 =>
        simp only [ishiftUp, irename, eraseO, shiftUp]
        exact LeO.app (ih1 c h1) (ih2 c h2)
  | abs b _ ihb =>
    cases P with
    | var _ => cases h
    | app _ _ => cases h
    | abs Pb =>
      cases h with
      | abs hb =>
        simp only [ishiftUp, irename, eraseO, shiftUp, ishiftUp_succ_eq]
        have hrec := ihb (c + 1) hb
        simp only [ishiftUp] at hrec
        exact LeO.abs hrec

theorem leO_isubst (j : Nat) {s t : ITerm} {S P : Term}
    (hs : LeO (eraseO s) (ofTerm S)) (ht : LeO (eraseO t) (ofTerm P)) :
    LeO (eraseO (isubst j s t)) (ofTerm (subst j S P)) := by
  induction t generalizing j P with
  | bot => exact LeO.bot _
  | var n k =>
    cases P with
    | var m =>
      cases ht
      simp only [isubst, subst]
      split
      · exact LeO.var _
      · split
        · rw [eraseO_cap]
          exact leO_ishiftUp j 0 hs
        · exact LeO.var _
    | app _ _ => cases ht
    | abs _ => cases ht
  | app t1 t2 _ ih1 ih2 =>
    cases P with
    | var _ => cases ht
    | abs _ => cases ht
    | app P1 P2 =>
      cases ht with
      | app h1 h2 => exact LeO.app (ih1 j h1) (ih2 j h2)
  | abs b _ ihb =>
    cases P with
    | var _ => cases ht
    | app _ _ => cases ht
    | abs Pb =>
      cases ht with
      | abs hb => exact LeO.abs (ihb (j + 1) hb)

/-- Simulation of IStep above an OTerm upper bound by pure BetaRed. -/
theorem iStep_sim_betaRed {t t' : ITerm} {P : Term}
    (hle : LeO (eraseO t) (ofTerm P)) (hs : IStep t t') :
    ∃ P', BetaRed P P' ∧ LeO (eraseO t') (ofTerm P') := by
  induction hs generalizing P with
  | beta_succ b u k m =>
    cases P with
    | var _ => cases hle
    | abs _ => cases hle
    | app P1 P2 =>
      cases hle with
      | app h1 h2 =>
        cases P1 with
        | var _ => cases h1
        | app _ _ => cases h1
        | abs Pb =>
          cases h1 with
          | abs hb =>
            refine ⟨subst 0 P2 Pb, betaRed_single (BetaStep.beta Pb P2), ?_⟩
            rw [eraseO_cap]
            exact leO_isubst 0 (by rw [eraseO_cap]; exact h2) hb
  | beta_zero _ _ _ => exact ⟨P, BetaRed.refl P, LeO.bot _⟩
  | app_bot _ _ => exact ⟨P, BetaRed.refl P, LeO.bot _⟩
  | abs_bot _ => exact ⟨P, BetaRed.refl P, LeO.bot _⟩
  | appL _ ih =>
    cases P with
    | var _ => cases hle
    | abs _ => cases hle
    | app P1 P2 =>
      cases hle with
      | app h1 h2 =>
        let ⟨P1', hred1, hle1⟩ := ih h1
        exact ⟨.app P1' P2, betaRed_appL hred1, LeO.app hle1 h2⟩
  | appR _ ih =>
    cases P with
    | var _ => cases hle
    | abs _ => cases hle
    | app P1 P2 =>
      cases hle with
      | app h1 h2 =>
        let ⟨P2', hred2, hle2⟩ := ih h2
        exact ⟨.app P1 P2', betaRed_appR hred2, LeO.app h1 hle2⟩
  | abs _ ih =>
    cases P with
    | var _ => cases hle
    | app _ _ => cases hle
    | abs Pb =>
      cases hle with
      | abs hb =>
        let ⟨Pb', hredb, hleb⟩ := ih hb
        exact ⟨.abs Pb', betaRed_abs hredb, LeO.abs hleb⟩

theorem iRed_sim_betaRed {t t' : ITerm} {P : Term}
    (hle : LeO (eraseO t) (ofTerm P)) (hred : IRed t t') :
    ∃ P', BetaRed P P' ∧ LeO (eraseO t') (ofTerm P') := by
  induction hred generalizing P with
  | refl _ => exact ⟨P, BetaRed.refl P, hle⟩
  | step hs _ ih =>
    let ⟨P1, h1, hle1⟩ := iStep_sim_betaRed hle hs
    let ⟨P', h2, hle'⟩ := ih hle1
    exact ⟨P', betaRed_trans h1 h2, hle'⟩

/-- Direct approximant omega(W) of a pure lambda-term W. -/
def omega : Term → OTerm
  | .var n => .var n
  | .abs b =>
    match omega b with
    | .bot => .bot
    | o => .abs o
  | .app (.abs _) _ => .bot
  | .app t u =>
    match omega t with
    | .bot => .bot
    | ot => .app ot (omega u)

/-- Covering relation linking indexed reducts back to pure beta-reducts. -/
inductive Covers : ITerm → Term → Prop where
  | bot (W : Term) : Covers .bot W
  | var (n k : Nat) : Covers (.var n k) (.var n)
  | app {t u : ITerm} {k : Nat} {W1 W2 : Term} :
      Covers t W1 → Covers u W2 → Covers (.app t u k) (.app W1 W2)
  | abs {b : ITerm} {k : Nat} {W : Term} :
      Covers b W → Covers (.abs b k) (.abs W)

theorem covers_labelAll (m : Nat) (W : Term) : Covers (labelAll m W) W := by
  induction W with
  | var n => exact Covers.var n m
  | app _ _ ih1 ih2 => exact Covers.app ih1 ih2
  | abs _ ih => exact Covers.abs ih

theorem covers_cap (k : Nat) {t : ITerm} {W : Term} (h : Covers t W) : Covers (cap k t) W := by
  cases h with
  | bot W => exact Covers.bot W
  | var n j => exact Covers.var n (min k j)
  | app h1 h2 => exact Covers.app h1 h2
  | abs hb => exact Covers.abs hb

theorem covers_ishiftUp (d c : Nat) {t : ITerm} {W : Term} (h : Covers t W) :
    Covers (ishiftUp d c t) (shiftUp d c W) := by
  induction h generalizing c with
  | bot W => exact Covers.bot _
  | var n k =>
    simp only [ishiftUp, irename, shiftUp]
    split <;> exact Covers.var _ k
  | app _ _ ih1 ih2 =>
    simp only [ishiftUp, irename, shiftUp]
    exact Covers.app (ih1 c) (ih2 c)
  | abs _ ihb =>
    simp only [ishiftUp, irename, shiftUp, ishiftUp_succ_eq]
    have hb := ihb (c + 1)
    simp only [ishiftUp] at hb
    exact Covers.abs hb

theorem covers_isubst (j : Nat) {s t : ITerm} {S W : Term}
    (hs : Covers s S) (ht : Covers t W) : Covers (isubst j s t) (subst j S W) := by
  induction ht generalizing j with
  | bot W => exact Covers.bot _
  | var n k =>
    simp only [isubst, subst]
    split
    · exact Covers.var _ k
    · split
      · exact covers_cap k (covers_ishiftUp j 0 hs)
      · exact Covers.var _ k
  | app _ _ ih1 ih2 => exact Covers.app (ih1 j) (ih2 j)
  | abs _ ihb => exact Covers.abs (ihb (j + 1))

theorem covers_iStep {t t' : ITerm} {W : Term} (hc : Covers t W) (hs : IStep t t') :
    ∃ W', BetaRed W W' ∧ Covers t' W' := by
  induction hs generalizing W with
  | beta_succ b u k m =>
    cases hc with
    | app h1 h2 =>
      cases h1 with
      | abs hb =>
        exact ⟨subst 0 _ _, betaRed_single (BetaStep.beta _ _),
               covers_cap (min m k) (covers_isubst 0 (covers_cap k h2) hb)⟩
  | beta_zero _ _ _ => exact ⟨W, BetaRed.refl W, Covers.bot W⟩
  | app_bot _ _ => exact ⟨W, BetaRed.refl W, Covers.bot W⟩
  | abs_bot _ => exact ⟨W, BetaRed.refl W, Covers.bot W⟩
  | appL _ ih =>
    cases hc with
    | app h1 h2 =>
      let ⟨W1', hred1, hc1⟩ := ih h1
      exact ⟨.app W1' _, betaRed_appL hred1, Covers.app hc1 h2⟩
  | appR _ ih =>
    cases hc with
    | app h1 h2 =>
      let ⟨W2', hred2, hc2⟩ := ih h2
      exact ⟨.app _ W2', betaRed_appR hred2, Covers.app h1 hc2⟩
  | abs _ ih =>
    cases hc with
    | abs hb =>
      let ⟨Wb', hredb, hcb⟩ := ih hb
      exact ⟨.abs Wb', betaRed_abs hredb, Covers.abs hcb⟩

theorem covers_iRed {t t' : ITerm} {W : Term} (hc : Covers t W) (hred : IRed t t') :
    ∃ W', BetaRed W W' ∧ Covers t' W' := by
  induction hred generalizing W with
  | refl _ => exact ⟨W, BetaRed.refl W, hc⟩
  | step hs _ ih =>
    let ⟨W1, h1, hc1⟩ := covers_iStep hc hs
    let ⟨W', h2, hc'⟩ := ih hc1
    exact ⟨W', betaRed_trans h1 h2, hc'⟩

theorem leO_ne_bot {a b : OTerm} (hle : LeO a b) (hne : a ≠ .bot) : b ≠ .bot := by
  cases hle with
  | bot _ => exact False.elim (hne rfl)
  | var _ => intro h; cases h
  | app _ _ => intro h; cases h
  | abs _ => intro h; cases h

theorem eraseO_ne_bot {q : ITerm} (hne : q ≠ .bot) : eraseO q ≠ .bot := by
  cases q with
  | bot => exact False.elim (hne rfl)
  | var _ _ => intro h; cases h
  | app _ _ _ => intro h; cases h
  | abs _ _ => intro h; cases h

theorem covers_inf_le_omega {Q : ITerm} {W : Term} (hc : Covers Q W) (hnf : IsINF Q) :
    LeO (eraseO Q) (omega W) := by
  induction hc with
  | bot W => exact LeO.bot (omega W)
  | var n k => exact LeO.var n
  | @abs b k Wb hb ihb =>
    have hb_ne : b ≠ .bot := by
      intro h0; subst h0; exact hnf .bot (IStep.abs_bot k)
    have hbnf : IsINF b := fun b' hs => hnf (.abs b' k) (IStep.abs hs)
    have hle : LeO (eraseO b) (omega Wb) := ihb hbnf
    have hom_ne : omega Wb ≠ .bot := leO_ne_bot hle (eraseO_ne_bot hb_ne)
    simp only [eraseO, omega]
    cases hom : omega Wb with
    | bot => exact False.elim (hom_ne hom)
    | var _ => rw [hom] at hle; exact LeO.abs hle
    | app _ _ => rw [hom] at hle; exact LeO.abs hle
    | abs _ => rw [hom] at hle; exact LeO.abs hle
  | @app q1 q2 k W1 W2 h1 h2 ih1 ih2 =>
    have hq1_ne : q1 ≠ .bot := by
      intro h0; subst h0; exact hnf .bot (IStep.app_bot q2 k)
    have hq1_noabs : ∀ b j, q1 ≠ .abs b j := by
      intro b j h0; subst h0
      cases j with
      | zero => exact hnf .bot (IStep.beta_zero b q2 k)
      | succ j' => exact hnf _ (IStep.beta_succ b q2 j' k)
    have hq1_nf : IsINF q1 := fun q1' hs => hnf (.app q1' q2 k) (IStep.appL hs)
    have hq2_nf : IsINF q2 := fun q2' hs => hnf (.app q1 q2' k) (IStep.appR hs)
    have hle1 : LeO (eraseO q1) (omega W1) := ih1 hq1_nf
    have hle2 : LeO (eraseO q2) (omega W2) := ih2 hq2_nf
    have hom1_ne : omega W1 ≠ .bot := leO_ne_bot hle1 (eraseO_ne_bot hq1_ne)
    have hW1_noabs : ∀ Wb, W1 ≠ .abs Wb := by
      intro Wb h0; subst h0
      cases h1 with
      | bot _ => exact hq1_ne rfl
      | abs _ => exact hq1_noabs _ _ rfl
    cases W1 with
    | abs Wb => exact False.elim (hW1_noabs Wb rfl)
    | var n =>
      simp only [eraseO, omega] at hle1 ⊢
      exact LeO.app hle1 hle2
    | app W1a W1b =>
      simp only [eraseO, omega]
      cases hom : omega (.app W1a W1b) with
      | bot => exact False.elim (hom1_ne hom)
      | var _ => rw [hom] at hle1; exact LeO.app hle1 hle2
      | app _ _ => rw [hom] at hle1; exact LeO.app hle1 hle2
      | abs _ => rw [hom] at hle1; exact LeO.app hle1 hle2

/-- Approximation Theorem for T F N -> nf:
    there exists a beta-reduct W of T such that any term P >=_O omega(W) satisfies P F N ->> nf. -/
theorem approximation_theorem {T F N nf : Term}
    (hred : BetaRed (.app (.app T F) N) nf) (hnf : IsBetaNF nf) :
    ∃ W : Term, BetaRed T W ∧
      ∀ P : Term, LeO (omega W) (ofTerm P) → BetaRed (.app (.app P F) N) nf := by
  let ⟨r, nfStar, hlift, hmin, herase⟩ := lift_betaRed hred
  let ⟨QStar, hTQ, hQnf⟩ := exists_inf (labelAll r T)
  have hredQ : IRed (labelAll r (.app (.app T F) N))
      (.app (.app QStar (labelAll r F) r) (labelAll r N) r) :=
    iRed_appL (iRed_appL hTQ)
  let ⟨ZStar, hnfZ, hQZ⟩ := iRed_confluent hlift hredQ
  have hnfStar_inf : IsINF nfStar := isINF_of_minLab_betaNF hmin (by rw [herase]; exact hnf)
  have hZeq : nfStar = ZStar := iRed_of_inf hnfStar_inf hnfZ
  subst hZeq
  let ⟨W, hTW, hcQW⟩ := covers_iRed (covers_labelAll r T) hTQ
  have hQleW : LeO (eraseO QStar) (omega W) := covers_inf_le_omega hcQW hQnf
  refine ⟨W, hTW, ?_⟩
  intro P hWP
  have hQP : LeO (eraseO QStar) (ofTerm P) := leO_trans hQleW hWP
  have hle_app : LeO (eraseO (.app (.app QStar (labelAll r F) r) (labelAll r N) r))
      (ofTerm (.app (.app P F) N)) := by
    simp only [eraseO, ofTerm, eraseO_labelAll]
    exact LeO.app (LeO.app hQP (leO_refl _)) (leO_refl _)
  let ⟨P', hPred, hle'⟩ := iRed_sim_betaRed hle_app hQZ
  rw [eraseO_of_minLab hmin, herase] at hle'
  have hP'eq : nf = P' := ofTerm_eq_of_leO hle'
  subst hP'eq
  exact hPred

/-! Part 6: Fixed-point combinator direct-approximant bound and main theorem -/

def HeadVar : Term → Prop
  | .var _ => True
  | .app t _ => HeadVar t
  | .abs _ => False

theorem headVar_betaStep {t t' : Term} (hv : HeadVar t) (hs : BetaStep t t') : HeadVar t' := by
  induction hs with
  | beta _ _ => exact False.elim hv
  | appL _ ih => exact ih hv
  | appR _ _ => exact hv
  | abs _ _ => exact False.elim hv

theorem headVar_or_abs_of_omega_ne_bot {t : Term} (h : omega t ≠ .bot) :
    HeadVar t ∨ ∃ b, t = .abs b := by
  induction t with
  | var _ => exact Or.inl trivial
  | abs b _ => exact Or.inr ⟨b, rfl⟩
  | app t1 t2 ih1 _ =>
    cases t1 with
    | abs _ => exact False.elim (h rfl)
    | var _ => exact Or.inl trivial
    | app t1a t1b =>
      simp only [omega] at h
      cases hom : omega (.app t1a t1b) with
      | bot => rw [hom] at h; exact False.elim (h rfl)
      | var _ =>
        have h1ne : omega (.app t1a t1b) ≠ .bot := by rw [hom]; intro hc; cases hc
        cases ih1 h1ne with
        | inl hv => exact Or.inl hv
        | inr habs => let ⟨_, heq⟩ := habs; cases heq
      | app _ _ =>
        have h1ne : omega (.app t1a t1b) ≠ .bot := by rw [hom]; intro hc; cases hc
        cases ih1 h1ne with
        | inl hv => exact Or.inl hv
        | inr habs => let ⟨_, heq⟩ := habs; cases heq
      | abs _ =>
        have h1ne : omega (.app t1a t1b) ≠ .bot := by rw [hom]; intro hc; cases hc
        cases ih1 h1ne with
        | inl hv => exact Or.inl hv
        | inr habs => let ⟨_, heq⟩ := habs; cases heq

theorem not_headVar_of_closed {t : Term} (hc : IsClosed t) : ¬ HeadVar t := by
  induction t with
  | var n =>
    simp only [IsClosed, NoFreeAbove] at hc
    omega
  | app t1 _ ih1 _ =>
    intro hv
    exact ih1 hc.1 hv
  | abs _ _ => intro hv; exact hv

theorem omega_mono_betaStep {t t' : Term} (hs : BetaStep t t') : LeO (omega t) (omega t') := by
  induction hs with
  | beta b a => exact LeO.bot _
  | abs _ ih =>
    simp only [omega]
    cases hom : omega _ with
    | bot => exact LeO.bot _
    | var n =>
      rw [hom] at ih
      have hne := leO_ne_bot ih (by intro hc; cases hc)
      cases hom' : omega _ with
      | bot => exact False.elim (hne hom')
      | var _ => rw [hom'] at ih; exact LeO.abs ih
      | app _ _ => rw [hom'] at ih; exact LeO.abs ih
      | abs _ => rw [hom'] at ih; exact LeO.abs ih
    | app a b =>
      rw [hom] at ih
      have hne := leO_ne_bot ih (by intro hc; cases hc)
      cases hom' : omega _ with
      | bot => exact False.elim (hne hom')
      | var _ => rw [hom'] at ih; exact LeO.abs ih
      | app _ _ => rw [hom'] at ih; exact LeO.abs ih
      | abs _ => rw [hom'] at ih; exact LeO.abs ih
    | abs b =>
      rw [hom] at ih
      have hne := leO_ne_bot ih (by intro hc; cases hc)
      cases hom' : omega _ with
      | bot => exact False.elim (hne hom')
      | var _ => rw [hom'] at ih; exact LeO.abs ih
      | app _ _ => rw [hom'] at ih; exact LeO.abs ih
      | abs _ => rw [hom'] at ih; exact LeO.abs ih
  | @appL t1 t1' u hs1 ih =>
    cases t1 with
    | abs _ => exact LeO.bot _
    | var _ => cases hs1
    | app t1a t1b =>
      simp only [omega]
      cases hom : omega (.app t1a t1b) with
      | bot => exact LeO.bot _
      | var _ | app _ _ | abs _ =>
        have h1ne : omega (.app t1a t1b) ≠ .bot := by rw [hom]; intro hc; cases hc
        have hv : HeadVar (.app t1a t1b) := by
          cases headVar_or_abs_of_omega_ne_bot h1ne with
          | inl h => exact h
          | inr h => let ⟨_, heq⟩ := h; cases heq
        have hv' : HeadVar t1' := headVar_betaStep hv hs1
        rw [hom] at ih
        have h1'ne : omega t1' ≠ .bot := leO_ne_bot ih (by intro hc; cases hc)
        cases t1' with
        | abs _ => exact False.elim hv'
        | var n =>
          simp only [omega] at ih ⊢
          exact LeO.app ih (leO_refl _)
        | app a b =>
          simp only [omega]
          cases hom' : omega (.app a b) with
          | bot => exact False.elim (h1'ne hom')
          | var _ => rw [hom'] at ih; exact LeO.app ih (leO_refl _)
          | app _ _ => rw [hom'] at ih; exact LeO.app ih (leO_refl _)
          | abs _ => rw [hom'] at ih; exact LeO.app ih (leO_refl _)
  | @appR t1 u u' _ ih =>
    cases t1 with
    | abs _ => exact LeO.bot _
    | var n => exact LeO.app (LeO.var n) ih
    | app t1a t1b =>
      simp only [omega]
      cases omega (.app t1a t1b) with
      | bot => exact LeO.bot _
      | var _ => exact LeO.app (leO_refl _) ih
      | app _ _ => exact LeO.app (leO_refl _) ih
      | abs _ => exact LeO.app (leO_refl _) ih

theorem omega_mono_betaRed {t t' : Term} (hred : BetaRed t t') : LeO (omega t) (omega t') := by
  induction hred with
  | refl _ => exact leO_refl _
  | step hs _ ih => exact leO_trans (omega_mono_betaStep hs) ih

theorem betaRed_app_var0 {U Z : Term} (h : BetaRed (.app (.var 0) U) Z) :
    ∃ U', Z = .app (.var 0) U' ∧ BetaRed U U' := by
  generalize heq : Term.app (.var 0) U = A at h
  induction h generalizing U with
  | refl _ => exact ⟨U, heq.symm, BetaRed.refl U⟩
  | step hs _ ih =>
    subst heq
    cases hs with
    | appL hs1 => cases hs1
    | appR hs2 =>
      let ⟨U', hZ, hred⟩ := ih rfl
      exact ⟨U', hZ, BetaRed.step hs2 hred⟩

def iterVar0 : Nat → Term → Term
  | 0, M => M
  | k + 1, M => .app (.var 0) (iterVar0 k M)

def iterVar0O : Nat → OTerm
  | 0 => .bot
  | k + 1 => .app (.var 0) (iterVar0O k)

def iterApp (F : Term) : Nat → Term → Term
  | 0, M => M
  | k + 1, M => .app F (iterApp F k M)

theorem leO_iterVar0 (k : Nat) (M : Term) : LeO (iterVar0O k) (ofTerm (iterVar0 k M)) := by
  induction k with
  | zero => exact LeO.bot _
  | succ k ih => exact LeO.app (LeO.var 0) ih

theorem subst_zero_iterVar0 (F M : Term) (k : Nat) :
    subst 0 F (iterVar0 k (shiftUp 1 0 M)) = iterApp F k M := by
  induction k with
  | zero =>
    exact (subst_shiftUp_cancel 0 1 0 (Nat.le_refl 0) (by omega) F M).trans (shiftUp_zero 0 M)
  | succ k ih =>
    simp only [iterVar0, subst, shiftUp_zero, iterApp, ih, Nat.lt_irrefl, ↓reduceIte]

theorem betaEq_iterApp_fix {F M : Term} (hfix : BetaEq (.app F M) M) (k : Nat) :
    BetaEq (iterApp F k M) M := by
  induction k with
  | zero => exact BetaEq.refl M
  | succ k ih => exact BetaEq.trans (betaEq_appR ih) hfix

theorem fp_omega_bound (o : OTerm) :
    ∀ U : Term, BetaEq U (.app (.var 0) U) → LeO o (omega U) →
      ∃ k : Nat, LeO o (iterVar0O k) := by
  induction o with
  | bot => intro _ _ _; exact ⟨0, LeO.bot .bot⟩
  | var n =>
    intro U heq hle
    let ⟨Z, hUZ, hvarZ⟩ := church_rosser heq
    let ⟨U', hZeq, _⟩ := betaRed_app_var0 hvarZ
    subst hZeq
    have hle' : LeO (.var n) (omega (.app (.var 0) U')) := leO_trans hle (omega_mono_betaRed hUZ)
    cases hle'
  | abs b _ =>
    intro U heq hle
    let ⟨Z, hUZ, hvarZ⟩ := church_rosser heq
    let ⟨U', hZeq, _⟩ := betaRed_app_var0 hvarZ
    subst hZeq
    have hle' : LeO (.abs b) (omega (.app (.var 0) U')) := leO_trans hle (omega_mono_betaRed hUZ)
    cases hle'
  | app o1 o2 _ ih2 =>
    intro U heq hle
    let ⟨Z, hUZ, hvarZ⟩ := church_rosser heq
    let ⟨U', hZeq, hUU'⟩ := betaRed_app_var0 hvarZ
    subst hZeq
    have hle' : LeO (.app o1 o2) (.app (.var 0) (omega U')) :=
      leO_trans hle (omega_mono_betaRed hUZ)
    cases hle' with
    | app ho1 ho2 =>
      have heqU' : BetaEq U' (.app (.var 0) U') :=
        BetaEq.trans (BetaEq.symm (betaEq_of_betaRed hUU'))
          (BetaEq.trans heq (betaEq_appR (betaEq_of_betaRed hUU')))
      let ⟨k, hk⟩ := ih2 U' heqU' ho2
      exact ⟨k + 1, LeO.app ho1 hk⟩

theorem fpc_omega_bound {T W : Term} (hT : IsFixedPointCombinator T) (hTW : BetaRed T W) :
    ∃ k : Nat, LeO (omega W) (.abs (iterVar0O k)) := by
  have hWcl : IsClosed W := noFreeAbove_betaRed hT.1 hTW
  by_cases hbot : omega W = .bot
  · rw [hbot]; exact ⟨0, LeO.bot _⟩
  · have hWabs : ∃ Wb, W = .abs Wb := by
      cases headVar_or_abs_of_omega_ne_bot hbot with
      | inl hv => exact False.elim (not_headVar_of_closed hWcl hv)
      | inr habs => exact habs
    let ⟨Wb, hWeq⟩ := hWabs
    subst hWeq
    have hWb_nf : NoFreeAbove 1 Wb := hWcl
    have hstep : BetaStep (.app (.abs Wb) (.var 0)) Wb := by
      have h0 : BetaStep (.app (.abs Wb) (.var 0)) (subst 0 (.var 0) Wb) :=
        BetaStep.beta Wb (.var 0)
      rw [subst_var0_self 0 Wb hWb_nf] at h0
      exact h0
    have hfpT : BetaEq (.app (.var 0) (.app T (.var 0))) (.app T (.var 0)) := hT.2 (.var 0)
    have hTW0 : BetaEq (.app T (.var 0)) (.app (.abs Wb) (.var 0)) :=
      betaEq_appL (betaEq_of_betaRed hTW)
    have hWb_eq : BetaEq Wb (.app (.var 0) Wb) :=
      BetaEq.trans (BetaEq.symm (BetaEq.ofStep hstep))
        (BetaEq.trans (BetaEq.symm hTW0)
          (BetaEq.trans (BetaEq.symm hfpT)
            (betaEq_appR (BetaEq.trans hTW0 (BetaEq.ofStep hstep)))))
    let ⟨k, hk⟩ := fp_omega_bound (omega Wb) Wb hWb_eq (leO_refl _)
    refine ⟨k, ?_⟩
    simp only [omega]
    cases hom : omega Wb with
    | bot => exact LeO.bot _
    | var _ => rw [hom] at hk; exact LeO.abs hk
    | app _ _ => rw [hom] at hk; exact LeO.abs hk
    | abs _ => rw [hom] at hk; exact LeO.abs hk

/-- The beta statement for all terms: `F`, `M` and the test argument `N` may have free
variables. -/
theorem fpc_least_all_terms {T F M N nf : Term} (hT : IsFixedPointCombinator T)
    (hfix : BetaEq (.app F M) M) (hTFN : HasBetaNF (.app (.app T F) N) nf) :
    HasBetaNF (.app M N) nf := by
  have hred : BetaRed (.app (.app T F) N) nf := betaRed_of_hasBetaNF hTFN
  let ⟨W, hTW, happrox⟩ := approximation_theorem hred hTFN.2
  let ⟨k, hk⟩ := fpc_omega_bound hT hTW
  let P : Term := .abs (iterVar0 k (shiftUp 1 0 M))
  have hleP : LeO (omega W) (ofTerm P) :=
    leO_trans hk (LeO.abs (leO_iterVar0 k (shiftUp 1 0 M)))
  have hPFN_red : BetaRed (.app (.app P F) N) nf := happrox P hleP
  have hPF_beta : BetaEq (.app P F) (iterApp F k M) := by
    have hs : BetaStep (.app P F) (subst 0 F (iterVar0 k (shiftUp 1 0 M))) :=
      BetaStep.beta (iterVar0 k (shiftUp 1 0 M)) F
    rw [subst_zero_iterVar0 F M k] at hs
    exact BetaEq.ofStep hs
  have hPF_M : BetaEq (.app P F) M := BetaEq.trans hPF_beta (betaEq_iterApp_fix hfix k)
  have hMN_nf : BetaEq (.app M N) nf :=
    BetaEq.trans (BetaEq.symm (betaEq_appL hPF_M)) (betaEq_of_betaRed hPFN_red)
  exact ⟨hMN_nf, hTFN.2⟩

theorem every_fpc_is_least : Goal := fun _ hT =>
  ⟨hT, fun _ _ _ _ hfix _ _ _ h => fpc_least_all_terms hT hfix h⟩

end FixedPointCombinatorLeastProof

theorem BR.solution : Boundless.Problems.Curated.EveryFixedPointCombinatorLeast.Goal :=
  FixedPointCombinatorLeastProof.every_fpc_is_least
