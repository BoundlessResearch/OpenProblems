import Boundless.Problems.Curated.HypercubeRoutingNumber
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace CS_A_ARCH_0031_Lower

open Boundless.Problems.Curated.HypercubeRoutingNumber

private abbrev Vert (n : ℕ) := Fin n → Bool

private def hammingDist {n : ℕ} (u v : Vert n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card

private lemma hammingDist_self {n : ℕ} (u : Vert n) : hammingDist u u = 0 := by
  simp [hammingDist]

private lemma hammingDist_comm {n : ℕ} (u v : Vert n) : hammingDist u v = hammingDist v u := by
  unfold hammingDist
  congr 1
  ext i
  simp [ne_comm]

private lemma hammingDist_triangle {n : ℕ} (u v w : Vert n) :
    hammingDist u w ≤ hammingDist u v + hammingDist v w := by
  unfold hammingDist
  calc
    (Finset.univ.filter (fun i : Fin n => u i ≠ w i)).card
        ≤ ((Finset.univ.filter (fun i : Fin n => u i ≠ v i)) ∪
            (Finset.univ.filter (fun i : Fin n => v i ≠ w i))).card := by
          refine Finset.card_le_card fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
          by_cases h : u i = v i
          · right; rw [← h]; exact hi
          · left; exact h
    _ ≤ (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card +
        (Finset.univ.filter (fun i : Fin n => v i ≠ w i)).card := Finset.card_union_le _ _

private lemma cubeAdj_symm {n : ℕ} {u v : Vert n} (h : CubeAdj u v) : CubeAdj v u := by
  change hammingDist u v = 1 at h
  change hammingDist v u = 1
  rw [hammingDist_comm]
  exact h

private lemma hammingDist_of_matchingStep {n : ℕ} {τ : Equiv.Perm (Vert n)}
    (hτ : IsMatchingStep τ) (v : Vert n) : hammingDist v (τ v) ≤ 1 := by
  rcases hτ.2 v with heq | hadj
  · rw [heq, hammingDist_self]; omega
  · change hammingDist v (τ v) = 1 at hadj; omega

private lemma hammingDist_list_prod_le {n : ℕ} :
    ∀ (l : List (Equiv.Perm (Vert n))), (∀ τ ∈ l, IsMatchingStep τ) →
      ∀ v : Vert n, hammingDist v (l.prod v) ≤ l.length
  | [], _, v => by simp [hammingDist_self]
  | τ :: rest, hl, v => by
      have hτ : IsMatchingStep τ := hl τ (by simp)
      have hrest : ∀ σ ∈ rest, IsMatchingStep σ := fun σ hσ => hl σ (by simp [hσ])
      have h1 := hammingDist_list_prod_le rest hrest v
      have h2 := hammingDist_of_matchingStep hτ (rest.prod v)
      have htri := hammingDist_triangle v (rest.prod v) (τ (rest.prod v))
      simp only [List.prod_cons, Equiv.Perm.mul_apply, List.length_cons]
      omega

private def parity {n : ℕ} (v : Vert n) : ZMod 2 :=
  ∑ i : Fin n, if v i then (1 : ZMod 2) else 0

private lemma parity_ne_of_cubeAdj {n : ℕ} {u v : Vert n} (h : CubeAdj u v) :
    parity v = parity u + 1 := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h
  have hdiff : u i₀ ≠ v i₀ := by
    have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin n => u i ≠ v i) := by
      rw [hi₀]; exact Finset.mem_singleton_self i₀
    exact (Finset.mem_filter.mp hmem).2
  have hsame : ∀ i : Fin n, i ≠ i₀ → u i = v i := by
    intro i hi
    by_contra hne
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n => u j ≠ v j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hi₀, Finset.mem_singleton] at hmem
    exact hi hmem
  unfold parity
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hsum_eq :
      ∑ i ∈ Finset.univ.erase i₀, (if v i then (1 : ZMod 2) else 0) =
      ∑ i ∈ Finset.univ.erase i₀, (if u i then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hsame i (Finset.ne_of_mem_erase hi)]
  rw [hsum_eq]
  have hbit : (if v i₀ then (1 : ZMod 2) else 0) = (if u i₀ then (1 : ZMod 2) else 0) + 1 := by
    cases hu : u i₀ <;> cases hv : v i₀ <;> simp_all
    decide
  rw [hbit]
  ring

private lemma zmod2_add_one_ne (b : ZMod 2) : b + 1 ≠ b := by
  intro h
  have h1 : (1 : ZMod 2) = 0 := by
    have := congrArg (fun x => x - b) h
    simp at this
  exact (by decide : (1 : ZMod 2) ≠ 0) h1

private lemma zmod2_eq_or_add_one (a b : ZMod 2) : a = b ∨ a = b + 1 := by
  have hdiff : a - b = 0 ∨ a - b = 1 := by
    rcases a - b with ⟨val, hval⟩
    interval_cases val
    · left; rfl
    · right; rfl
  rcases hdiff with h0 | h1
  · left; exact sub_eq_zero.mp h0
  · right
    have := congrArg (fun x => x + b) h1
    simpa [add_comm] using this

private def flipCoord {n : ℕ} (j : Fin n) : Equiv.Perm (Vert n) where
  toFun v := Function.update v j (!v j)
  invFun v := Function.update v j (!v j)
  left_inv v := by
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [Function.update, h]
  right_inv v := by
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [Function.update, h]

private lemma flipCoord_invol {n : ℕ} (j : Fin n) (v : Vert n) :
    flipCoord j (flipCoord j v) = v :=
  (flipCoord j).left_inv v

private lemma flipCoord_cubeAdj {n : ℕ} (j : Fin n) (v : Vert n) :
    CubeAdj v (flipCoord j v) := by
  unfold CubeAdj
  have hfilt : (Finset.univ.filter (fun i : Fin n => v i ≠ flipCoord j v i)) = {j} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, flipCoord, Equiv.coe_fn_mk]
    by_cases h : i = j
    · subst h; simp
    · simp [Function.update, h]
  rw [hfilt, Finset.card_singleton]

private lemma card_parity_eq {n : ℕ} (hn : 1 ≤ n) (b : ZMod 2) :
    (Finset.univ.filter (fun v : Vert n => parity v = b)).card = 2 ^ (n - 1) := by
  let j0 : Fin n := ⟨0, by omega⟩
  let A : Finset (Vert n) := Finset.univ.filter (fun v : Vert n => parity v = b)
  let B : Finset (Vert n) := Finset.univ.filter (fun v : Vert n => parity v = b + 1)
  have hcard_eq : A.card = B.card := by
    refine Finset.card_bij (fun v _ => flipCoord j0 v) ?_ ?_ ?_
    · intro v hv
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [parity_ne_of_cubeAdj (flipCoord_cubeAdj j0 v), hv]
    · intro u _ v _ huv
      exact (flipCoord j0).injective huv
    · intro w hw
      refine ⟨flipCoord j0 w, ?_, flipCoord_invol j0 w⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hp := parity_ne_of_cubeAdj (flipCoord_cubeAdj j0 w)
      rw [hw] at hp
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      calc
        parity (flipCoord j0 w) = b + 1 + 1 := hp
        _ = b + (1 + 1) := by ring
        _ = b := by rw [h11, add_zero]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
    exact zmod2_add_one_ne b (hvB.symm.trans hvA)
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod2_eq_or_add_one (parity v) b
  have htot : A.card + B.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    simp [Vert]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  change A.card = 2 ^ (n - 1)
  omega

private def restrictInv {n : ℕ} (τ : Equiv.Perm (Vert n)) (S : Finset (Vert n))
    (hinvol : ∀ v, τ (τ v) = v) : Equiv.Perm (Vert n) where
  toFun v := if v ∈ S ∨ τ v ∈ S then τ v else v
  invFun v := if v ∈ S ∨ τ v ∈ S then τ v else v
  left_inv v := by
    by_cases h : v ∈ S ∨ τ v ∈ S
    · have h'' : τ v ∈ S ∨ v ∈ S := h.symm
      dsimp only
      simp only [h, ↓reduceIte, hinvol v]
      simp only [h'', ↓reduceIte]
    · dsimp only
      simp only [h, ↓reduceIte]
  right_inv v := by
    by_cases h : v ∈ S ∨ τ v ∈ S
    · have h'' : τ v ∈ S ∨ v ∈ S := h.symm
      dsimp only
      simp only [h, ↓reduceIte, hinvol v]
      simp only [h'', ↓reduceIte]
    · dsimp only
      simp only [h, ↓reduceIte]

private lemma sign_restrictInv {n : ℕ} (τ : Equiv.Perm (Vert n))
    (hinvol : ∀ v, τ (τ v) = v) (hflip : ∀ v, parity (τ v) = parity v + 1) :
    ∀ S : Finset (Vert n), (∀ v ∈ S, parity v = 0) →
      Equiv.Perm.sign (restrictInv τ S hinvol) = (-1 : ℤˣ) ^ S.card := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro _
      have hid : restrictInv τ ∅ hinvol = 1 := by
        ext v; simp [restrictInv]
      rw [hid, map_one, Finset.card_empty, pow_zero]
  | @insert a S ha ih =>
      intro hpar
      have ha0 : parity a = 0 := hpar a (Finset.mem_insert_self a S)
      have hS0 : ∀ v ∈ S, parity v = 0 := fun v hv => hpar v (Finset.mem_insert_of_mem hv)
      have hτa_ne : τ a ≠ a := by
        intro heq
        have hp := hflip a
        rw [heq] at hp
        exact zmod2_add_one_ne (parity a) hp.symm
      have hτa_notS : τ a ∉ S := by
        intro hmem
        have hp1 : parity (τ a) = 0 := hS0 (τ a) hmem
        have hp2 : parity (τ a) = 1 := by rw [hflip a, ha0]; ring
        rw [hp1] at hp2
        exact (by decide : (0 : ZMod 2) ≠ 1) hp2
      have hcomp :
          restrictInv τ (insert a S) hinvol =
          Equiv.swap a (τ a) * restrictInv τ S hinvol := by
        refine Equiv.Perm.ext fun v => ?_
        simp only [Equiv.Perm.mul_apply, restrictInv, Equiv.coe_fn_mk]
        by_cases hva : v = a
        · subst hva
          have hnot : ¬ (v ∈ S ∨ τ v ∈ S) := by tauto
          have hin : v ∈ insert v S ∨ τ v ∈ insert v S := Or.inl (Finset.mem_insert_self v S)
          simp only [hin, hnot, ↓reduceIte, Equiv.swap_apply_left]
        · by_cases hvτa : v = τ a
          · subst hvτa
            have hnot : ¬ (τ a ∈ S ∨ τ (τ a) ∈ S) := by
              rw [hinvol a]; tauto
            have hin : τ a ∈ insert a S ∨ τ (τ a) ∈ insert a S :=
              Or.inr (by rw [hinvol a]; exact Finset.mem_insert_self a S)
            simp only [hin, hnot, ↓reduceIte]
            rw [hinvol a, Equiv.swap_apply_right]
          · have hτv_ne_a : τ v ≠ a := by
              intro h; apply hvτa; rw [← h, hinvol v]
            have hτv_ne_τa : τ v ≠ τ a := fun h => hva (τ.injective h)
            by_cases hS : v ∈ S ∨ τ v ∈ S
            · have hS' : v ∈ insert a S ∨ τ v ∈ insert a S := by
                rcases hS with h1 | h2
                · left; exact Finset.mem_insert_of_mem h1
                · right; exact Finset.mem_insert_of_mem h2
              simp only [hS, hS', ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hτv_ne_a hτv_ne_τa]
            · have hS' : ¬ (v ∈ insert a S ∨ τ v ∈ insert a S) := by
                simp only [Finset.mem_insert, not_or] at hS ⊢
                exact ⟨⟨hva, hS.1⟩, ⟨hτv_ne_a, hS.2⟩⟩
              simp only [hS, hS', ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hva hvτa]
      rw [hcomp, map_mul, Equiv.Perm.sign_swap hτa_ne.symm, ih hS0,
        Finset.card_insert_of_notMem ha, pow_succ']

private lemma sign_eq_one_of_full_matching {n : ℕ} (hn : 2 ≤ n)
    (τ : Equiv.Perm (Vert n)) (hinvol : ∀ v, τ (τ v) = v)
    (hadj : ∀ v, CubeAdj v (τ v)) : Equiv.Perm.sign τ = 1 := by
  have hflip : ∀ v, parity (τ v) = parity v + 1 := fun v => parity_ne_of_cubeAdj (hadj v)
  let E : Finset (Vert n) := Finset.univ.filter (fun v : Vert n => parity v = 0)
  have hfull : restrictInv τ E hinvol = τ := by
    ext v
    simp only [restrictInv, Equiv.coe_fn_mk]
    have hmem : v ∈ E ∨ τ v ∈ E := by
      rcases zmod2_eq_or_add_one (parity v) 0 with h0 | h1
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, h0⟩
      · right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ (τ v), ?_⟩
        rw [hflip v, h1]
        decide
    simp [hmem]
  rw [← hfull, sign_restrictInv τ hinvol hflip E (fun v hv => (Finset.mem_filter.mp hv).2)]
  have hEcard : E.card = 2 ^ (n - 1) := card_parity_eq (by omega) 0
  rw [hEcard]
  have heven : Even (2 ^ (n - 1)) := by
    obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
    rw [hm, pow_succ']
    exact ⟨2 ^ m, by ring⟩
  exact heven.neg_one_pow

private lemma all_steps_full_of_exact_dist {n : ℕ} (hn : 1 ≤ n) :
    ∀ (l : List (Equiv.Perm (Vert n))), (∀ τ ∈ l, IsMatchingStep τ) →
      ∀ (b : ZMod 2), (∀ v : Vert n, parity v = b → hammingDist v (l.prod v) = l.length) →
      ∀ τ ∈ l, ∀ v : Vert n, CubeAdj v (τ v)
  | [], _, _, _ => fun τ hτ => by simp at hτ
  | τ :: rest, hl, b, hdist => by
      have hτ : IsMatchingStep τ := hl τ (by simp)
      have hrest : ∀ σ ∈ rest, IsMatchingStep σ := fun σ hσ => hl σ (by simp [hσ])
      have hdist_rest : ∀ v : Vert n, parity v = b → hammingDist v (rest.prod v) = rest.length := by
        intro v hv
        have h1 := hammingDist_list_prod_le rest hrest v
        have h2 := hammingDist_of_matchingStep hτ (rest.prod v)
        have h3 := hammingDist_triangle v (rest.prod v) (τ (rest.prod v))
        have h4 := hdist v hv
        simp only [List.prod_cons, Equiv.Perm.mul_apply, List.length_cons] at h4
        omega
      have ih := all_steps_full_of_exact_dist hn rest hrest b hdist_rest
      have hflip_rest : ∀ σ ∈ rest, ∀ u : Vert n, parity (σ u) = parity u + 1 :=
        fun σ hσ u => parity_ne_of_cubeAdj (ih σ hσ u)
      have hpar_prod : ∀ (ls : List (Equiv.Perm (Vert n))),
          (∀ σ ∈ ls, ∀ u : Vert n, parity (σ u) = parity u + 1) →
          ∀ v : Vert n, parity (ls.prod v) = parity v + (ls.length : ZMod 2) := by
        intro ls
        induction ls with
        | nil => intro _ v; simp
        | cons σ tl ihls =>
            intro hls v
            simp only [List.prod_cons, Equiv.Perm.mul_apply, List.length_cons, Nat.cast_add,
              Nat.cast_one]
            rw [hls σ (by simp), ihls (fun s hs => hls s (by simp [hs])) v]
            ring
      let b' : ZMod 2 := b + (rest.length : ZMod 2)
      let A : Finset (Vert n) := Finset.univ.filter (fun v : Vert n => parity v = b)
      let A' : Finset (Vert n) := Finset.univ.filter (fun u : Vert n => parity u = b')
      have himg_sub : A.image rest.prod ⊆ A' := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
        simp only [A, A', Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [hpar_prod rest hflip_rest v, hv]
      have himg_eq : A.image rest.prod = A' := by
        refine Finset.eq_of_subset_of_card_le himg_sub ?_
        rw [Finset.card_image_of_injective _ rest.prod.injective,
          card_parity_eq hn b, card_parity_eq hn b']
      have hτ_on_A' : ∀ u ∈ A', CubeAdj u (τ u) := by
        intro u hu
        rw [← himg_eq] at hu
        rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
        have hvb : parity v = b := (Finset.mem_filter.mp hv).2
        have h1 := hammingDist_list_prod_le rest hrest v
        have h2 := hammingDist_of_matchingStep hτ (rest.prod v)
        have h3 := hammingDist_triangle v (rest.prod v) (τ (rest.prod v))
        have h4 := hdist v hvb
        simp only [List.prod_cons, Equiv.Perm.mul_apply, List.length_cons] at h4
        have h5 : hammingDist (rest.prod v) (τ (rest.prod v)) = 1 := by omega
        exact h5
      let B' : Finset (Vert n) := Finset.univ.filter (fun u : Vert n => parity u = b' + 1)
      have hτ_img_sub : A'.image τ ⊆ B' := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
        simp only [A', B', Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [parity_ne_of_cubeAdj (hτ_on_A' u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)), hu]
      have hτ_img_eq : A'.image τ = B' := by
        refine Finset.eq_of_subset_of_card_le hτ_img_sub ?_
        rw [Finset.card_image_of_injective _ τ.injective,
          card_parity_eq hn b', card_parity_eq hn (b' + 1)]
      have hτ_all : ∀ u : Vert n, CubeAdj u (τ u) := by
        intro u
        rcases zmod2_eq_or_add_one (parity u) b' with hA | hB
        · exact hτ_on_A' u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hA⟩)
        · have huB : u ∈ B' := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hB⟩
          rw [← hτ_img_eq] at huB
          rcases Finset.mem_image.mp huB with ⟨w, hw, rfl⟩
          rw [hτ.1 w]
          exact cubeAdj_symm (hτ_on_A' w hw)
      intro σ hσ
      rcases List.mem_cons.mp hσ with rfl | hmem
      · exact hτ_all
      · exact ih σ hmem

private def antipodal (n : ℕ) : Equiv.Perm (Vert n) where
  toFun v i := !v i
  invFun v i := !v i
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp

private lemma antipodal_eq_prod_flips (n : ℕ) :
    antipodal n = ((List.finRange n).map flipCoord).prod := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      ∀ (v : Vert n) (i : Fin n),
        ((l.map flipCoord).prod v) i = if i ∈ l then !v i else v i := by
    intro l
    induction l with
    | nil => intro _ v i; simp
    | cons j tl ihl =>
        intro hnd v i
        rcases List.nodup_cons.mp hnd with ⟨hjtl, hndtl⟩
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, flipCoord,
          Equiv.coe_fn_mk, List.mem_cons]
        by_cases hij : i = j
        · subst hij
          simp [Function.update, ihl hndtl v i, hjtl]
        · simp [Function.update, hij, ihl hndtl v i]
  ext v i
  have h := haux (List.finRange n) (List.nodup_finRange n) v i
  simp [antipodal, h]

private lemma sign_antipodal {n : ℕ} (hn : 2 ≤ n) :
    Equiv.Perm.sign (antipodal n) = 1 := by
  rw [antipodal_eq_prod_flips, map_list_prod]
  refine List.prod_eq_one fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨τ, hτ, rfl⟩
  rcases List.mem_map.mp hτ with ⟨j, _, rfl⟩
  exact sign_eq_one_of_full_matching hn (flipCoord j) (flipCoord_invol j) (flipCoord_cubeAdj j)

private lemma hypercube_routing_lower : Lower := by
  intro n hn hle
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  let w1 : Vert n := fun i => decide (i = j0)
  let w2 : Vert n := fun i => decide (i = j1)
  have hj01 : j0 ≠ j1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [j0, j1] at hv
  have hw12 : w1 ≠ w2 := by
    intro h
    have hv := congrFun h j0
    simp [w1, w2, hj01] at hv
  have hw_par : ∀ j : Fin n, parity (fun i : Fin n => decide (i = j)) = 1 := by
    intro j
    unfold parity
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hw1_par : parity w1 = 1 := hw_par j0
  have hw2_par : parity w2 = 1 := hw_par j1
  let π : Equiv.Perm (Vert n) := antipodal n * Equiv.swap w1 w2
  have hsign_pi : Equiv.Perm.sign π = -1 := by
    simp only [π, map_mul, sign_antipodal (by omega : 2 ≤ n), Equiv.Perm.sign_swap hw12, one_mul]
  obtain ⟨l, hlen, hsteps, hprod⟩ := hle π
  have hdist_even : ∀ v : Vert n, parity v = 0 → hammingDist v (l.prod v) = n := by
    intro v hv0
    have hne1 : v ≠ w1 := by
      intro h; subst h; rw [hw1_par] at hv0; exact (by decide : (1 : ZMod 2) ≠ 0) hv0
    have hne2 : v ≠ w2 := by
      intro h; subst h; rw [hw2_par] at hv0; exact (by decide : (1 : ZMod 2) ≠ 0) hv0
    rw [hprod]
    have hpi : π v = antipodal n v := by
      simp [π, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    rw [hpi]
    unfold hammingDist antipodal
    simp
  have h0par : parity (fun _ : Fin n => false) = 0 := by
    simp [parity]
  have hlen_ge : n ≤ l.length := by
    have h1 := hammingDist_list_prod_le l hsteps (fun _ : Fin n => false)
    have h2 := hdist_even (fun _ : Fin n => false) h0par
    omega
  have hlen_eq : l.length = n := by omega
  have hdist_len : ∀ v : Vert n, parity v = 0 → hammingDist v (l.prod v) = l.length := by
    intro v hv
    rw [hlen_eq]
    exact hdist_even v hv
  have hall_full := all_steps_full_of_exact_dist (by omega) l hsteps 0 hdist_len
  have hsign_l : Equiv.Perm.sign l.prod = 1 := by
    rw [map_list_prod]
    refine List.prod_eq_one fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨τ, hτ, rfl⟩
    exact sign_eq_one_of_full_matching (by omega) τ (hsteps τ hτ).1 (hall_full τ hτ)
  rw [hprod, hsign_pi] at hsign_l
  exact (by decide : (-1 : ℤˣ) ≠ 1) hsign_l

end CS_A_ARCH_0031_Lower

theorem BR.solution : Boundless.Problems.Curated.HypercubeRoutingNumber.Lower :=
  CS_A_ARCH_0031_Lower.hypercube_routing_lower
