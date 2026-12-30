import Boundless.Problems.Curated.SCombinatorWordProblem
import Mathlib.Computability.RE
import Mathlib.Data.List.GetD
import Mathlib.Order.Prod.Lex.Basic

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem

theorem enc_injective : Function.Injective enc := by
  intro a
  induction a with
  | s => intro b h; cases b with
    | s => rfl
    | app c d => simp [enc] at h
  | app a1 a2 ih1 ih2 =>
    intro b h; cases b with
    | s => simp [enc] at h
    | app b1 b2 =>
      simp only [enc, Nat.add_right_cancel_iff] at h
      have h' := congrArg Nat.unpair h
      simp only [Nat.unpair_pair, Prod.mk.injEq] at h'
      rw [ih1 h'.1, ih2 h'.2]

theorem conv_appL {a a' b : STerm} (h : Conv a a') : Conv (.app a b) (.app a' b) := by
  induction h with
  | step r => exact .step (.appL r)
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem conv_appR {a b b' : STerm} (h : Conv b b') : Conv (.app a b) (.app a b') := by
  induction h with
  | step r => exact .step (.appR r)
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem conv_app {a a' b b' : STerm} (h1 : Conv a a') (h2 : Conv b b') :
    Conv (.app a b) (.app a' b') := .trans (conv_appL h1) (conv_appR h2)

theorem conv_of_reflTransGen {a b : STerm} (h : Relation.ReflTransGen Red a b) : Conv a b := by
  induction h with
  | refl => exact .refl _
  | tail _ r ih => exact .trans ih (.step r)

inductive Par : STerm → STerm → Prop
  | s : Par .s .s
  | app {a a' b b' : STerm} : Par a a' → Par b b' → Par (.app a b) (.app a' b')
  | redex {x x' y y' z z' : STerm} : Par x x' → Par y y' → Par z z' →
      Par (.app (.app (.app .s x) y) z) (.app (.app x' z') (.app y' z'))

theorem Par.rfl' : ∀ a : STerm, Par a a
  | .s => .s
  | .app a b => .app (Par.rfl' a) (Par.rfl' b)

theorem Par.of_red {a b : STerm} (h : Red a b) : Par a b := by
  induction h with
  | redex x y z => exact .redex (Par.rfl' x) (Par.rfl' y) (Par.rfl' z)
  | appL _ ih => exact .app ih (Par.rfl' _)
  | appR _ ih => exact .app (Par.rfl' _) ih

abbrev RedStar := Relation.ReflTransGen Red

theorem RedStar.appL {a a' b : STerm} (h : RedStar a a') : RedStar (.app a b) (.app a' b) := by
  induction h with
  | refl => exact .refl
  | tail _ r ih => exact .tail ih (.appL r)

theorem RedStar.appR {a b b' : STerm} (h : RedStar b b') : RedStar (.app a b) (.app a b') := by
  induction h with
  | refl => exact .refl
  | tail _ r ih => exact .tail ih (.appR r)

theorem RedStar.app {a a' b b' : STerm} (h1 : RedStar a a') (h2 : RedStar b b') :
    RedStar (.app a b) (.app a' b') := h1.appL.trans h2.appR

theorem Par.toRedStar {a b : STerm} (h : Par a b) : RedStar a b := by
  induction h with
  | s => exact .refl
  | app _ _ ih1 ih2 => exact RedStar.app ih1 ih2
  | @redex x x' y y' z z' _ _ _ ihx ihy ihz =>
    exact Relation.ReflTransGen.head (Red.redex x y z)
      (RedStar.app (RedStar.app ihx ihz) (RedStar.app ihy ihz))

def dev : STerm → STerm
  | .s => .s
  | .app (.app (.app .s x) y) z => .app (.app (dev x) (dev z)) (.app (dev y) (dev z))
  | .app a b => .app (dev a) (dev b)

theorem dev_redex (x y z : STerm) :
    dev (.app (.app (.app .s x) y) z) = .app (.app (dev x) (dev z)) (.app (dev y) (dev z)) := by
  simp [dev]

theorem dev_app_cases (a : STerm) :
    (∃ x y, a = .app (.app .s x) y) ∨ ∀ b, dev (.app a b) = .app (dev a) (dev b) := by
  match a with
  | .s => right; intro b; simp [dev]
  | .app .s x => right; intro b; simp [dev]
  | .app (.app .s x) y => left; exact ⟨x, y, rfl⟩
  | .app (.app (.app u v) x) y => right; intro b; simp [dev]

theorem dev_Sxy (x y : STerm) : dev (.app (.app .s x) y) = .app (.app .s (dev x)) (dev y) := by
  simp [dev]

theorem par_Sxy_inv {x y t : STerm} (h : Par (.app (.app .s x) y) t) :
    ∃ x' y', t = .app (.app .s x') y' ∧ Par x x' ∧ Par y y' := by
  cases h with
  | app h1 h2 =>
    cases h1 with
    | app h3 h4 =>
      cases h3
      exact ⟨_, _, rfl, h4, h2⟩

theorem par_dev {a b : STerm} (h : Par a b) : Par b (dev a) := by
  induction h with
  | s => exact .s
  | @app a a' b b' ha hb iha ihb =>
    rcases dev_app_cases a with ⟨x, y, rfl⟩ | hd
    · obtain ⟨x', y', rfl, hx, hy⟩ := par_Sxy_inv ha
      rw [dev_Sxy] at iha
      obtain ⟨x'', y'', he, hx', hy'⟩ := par_Sxy_inv iha
      cases he
      rw [dev_redex]
      exact .redex hx' hy' ihb
    · rw [hd]
      exact .app iha ihb
  | redex _ _ _ ihx ihy ihz =>
    rw [dev_redex]
    exact .app (.app ihx ihz) (.app ihy ihz)

theorem par_diamond {a b c : STerm} (hb : Par a b) (hc : Par a c) :
    ∃ d, Par b d ∧ Par c d := ⟨dev a, par_dev hb, par_dev hc⟩

theorem redStar_iff_parStar {a b : STerm} : RedStar a b ↔ Relation.ReflTransGen Par a b := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ r ih => exact .tail ih (Par.of_red r)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ p ih => exact ih.trans p.toRedStar

theorem confluent {a b c : STerm} (hb : RedStar a b) (hc : RedStar a c) :
    ∃ d, RedStar b d ∧ RedStar c d := by
  rw [redStar_iff_parStar] at hb hc
  have := Relation.church_rosser (r := Par)
    (fun a b c hb hc => by
      obtain ⟨d, h1, h2⟩ := par_diamond hb hc
      exact ⟨d, Relation.ReflGen.single h1, Relation.ReflTransGen.single h2⟩) hb hc
  obtain ⟨d, h1, h2⟩ := this
  exact ⟨d, redStar_iff_parStar.2 h1, redStar_iff_parStar.2 h2⟩

theorem conv_of_join {a b c : STerm} (ha : RedStar a c) (hb : RedStar b c) : Conv a b := by
  have h1 : ∀ {u v : STerm}, RedStar u v → Conv u v := by
    intro u v h
    induction h with
    | refl => exact .refl _
    | tail _ r ih => exact .trans ih (.step r)
  exact .trans (h1 ha) (.symm (h1 hb))

theorem conv_iff_join {a b : STerm} : Conv a b ↔ ∃ c, RedStar a c ∧ RedStar b c := by
  constructor
  · intro h
    induction h with
    | step r => exact ⟨_, .single r, .refl⟩
    | refl a => exact ⟨a, .refl, .refl⟩
    | symm _ ih => obtain ⟨c, h1, h2⟩ := ih; exact ⟨c, h2, h1⟩
    | trans _ _ ih1 ih2 =>
      obtain ⟨c1, h1, h2⟩ := ih1
      obtain ⟨c2, h3, h4⟩ := ih2
      obtain ⟨d, h5, h6⟩ := confluent h2 h3
      exact ⟨d, h1.trans h5, h4.trans h6⟩
  · rintro ⟨c, h1, h2⟩; exact conv_of_join h1 h2

def NF (a : STerm) : Prop := ∀ b, ¬ Red a b

theorem redStar_nf {a b : STerm} (h : RedStar a b) (ha : NF a) : b = a := by
  induction h with
  | refl => rfl
  | tail _ r ih => subst ih; exact absurd r (ha _)

theorem conv_nf_iff {a b : STerm} (ha : NF a) (hb : NF b) : Conv a b ↔ a = b := by
  constructor
  · intro h
    obtain ⟨c, h1, h2⟩ := conv_iff_join.1 h
    rw [← redStar_nf h1 ha, ← redStar_nf h2 hb]
  · rintro rfl; exact .refl _

def dec : ℕ → STerm
  | 0 => .s
  | n + 1 => .app (dec n.unpair.1) (dec n.unpair.2)
decreasing_by
  · have := Nat.unpair_left_le n; omega
  · have := Nat.unpair_right_le n; omega

theorem dec_enc : ∀ t : STerm, dec (enc t) = t
  | .s => by simp [enc, dec]
  | .app a b => by
    rw [enc, dec]; simp [Nat.unpair_pair, dec_enc a, dec_enc b]

theorem enc_dec (n : ℕ) : enc (dec n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [dec, enc]
    | succ m =>
      rw [dec, enc, ih _ (by have := Nat.unpair_left_le m; omega),
        ih _ (by have := Nat.unpair_right_le m; omega), Nat.pair_unpair]

theorem goal_iff_computablePred :
    Goal ↔ ComputablePred (fun n : ℕ => Conv (dec n.unpair.1) (dec n.unpair.2)) := by
  constructor
  · rintro ⟨f, hf, hc⟩
    have key : ∀ n, f n = true ↔ Conv (dec n.unpair.1) (dec n.unpair.2) := by
      intro n
      have := hc (dec n.unpair.1) (dec n.unpair.2)
      rwa [enc_dec, enc_dec, Nat.pair_unpair] at this
    classical
    refine ⟨inferInstance, ?_⟩
    refine hf.of_eq fun n => ?_
    by_cases h : f n = true
    · simp [h, (key n).1 h]
    · have h' : ¬ Conv (dec n.unpair.1) (dec n.unpair.2) := fun c => h ((key n).2 c)
      simp [h', h]
  · rintro ⟨D, hD⟩
    refine ⟨_, hD, fun P Q => ?_⟩
    simp [Nat.unpair_pair, dec_enc]

def redexT : STerm → STerm → List STerm
  | .app (.app .s x) y, z => [.app (.app x z) (.app y z)]
  | _, _ => []

def redsT : STerm → List STerm
  | .s => []
  | .app a b => (redsT a).map (fun a' => .app a' b) ++ (redsT b).map (fun b' => .app a b') ++ redexT a b

theorem mem_redexT {a b c : STerm} :
    c ∈ redexT a b ↔ ∃ x y, a = .app (.app .s x) y ∧ c = .app (.app x b) (.app y b) := by
  match a with
  | .s => simp [redexT]
  | .app .s x => simp [redexT]
  | .app (.app .s x) y => simp [redexT]
  | .app (.app (.app u v) x) y => simp [redexT]

theorem mem_redsT {a c : STerm} : c ∈ redsT a ↔ Red a c := by
  induction a generalizing c with
  | s => simp [redsT]; intro h; cases h
  | app a b iha ihb =>
    simp only [redsT, List.mem_append, List.mem_map, mem_redexT, iha, ihb]
    constructor
    · rintro ((⟨a', h, rfl⟩ | ⟨b', h, rfl⟩) | ⟨x, y, rfl, rfl⟩)
      · exact .appL h
      · exact .appR h
      · exact .redex x y b
    · intro h
      cases h with
      | redex x y z => exact Or.inr ⟨x, y, rfl, rfl⟩
      | appL h => exact Or.inl (Or.inl ⟨_, h, rfl⟩)
      | appR h => exact Or.inl (Or.inr ⟨_, h, rfl⟩)

def redexCode (p q : ℕ) : List ℕ :=
  if p ≠ 0 ∧ (p - 1).unpair.1 ≠ 0 ∧ ((p - 1).unpair.1 - 1).unpair.1 = 0 then
    [Nat.pair (Nat.pair ((p - 1).unpair.1 - 1).unpair.2 q + 1)
      (Nat.pair (p - 1).unpair.2 q + 1) + 1]
  else []

def body (n : ℕ) (L : List (List ℕ)) : List ℕ :=
  (L.getD (n - 1).unpair.1 []).map (fun a' => Nat.pair a' (n - 1).unpair.2 + 1) ++
  (L.getD (n - 1).unpair.2 []).map (fun b' => Nat.pair (n - 1).unpair.1 b' + 1) ++
  redexCode (n - 1).unpair.1 (n - 1).unpair.2

def reds : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    (reds n.unpair.1).map (fun a' => Nat.pair a' n.unpair.2 + 1) ++
    (reds n.unpair.2).map (fun b' => Nat.pair n.unpair.1 b' + 1) ++
    redexCode n.unpair.1 n.unpair.2
decreasing_by
  · have := Nat.unpair_left_le n; omega
  · have := Nat.unpair_right_le n; omega

theorem body_spec (n : ℕ) : body n ((List.range n).map reds) = reds n := by
  cases n with
  | zero => simp [body, redexCode, reds]
  | succ m =>
    have h1 : m.unpair.1 < m + 1 := by have := Nat.unpair_left_le m; omega
    have h2 : m.unpair.2 < m + 1 := by have := Nat.unpair_right_le m; omega
    rw [reds, body]
    simp only [Nat.add_sub_cancel]
    rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getD_eq_getElem _ _ (by simpa using h2)]
    simp

theorem reds_primrec : Primrec reds := by
  have hg : Primrec₂ (fun (_ : Unit) (L : List (List ℕ)) => some (body L.length L)) := by
    refine Primrec.option_some.comp₂ ?_
    have hn : Primrec₂ (fun (_ : Unit) (L : List (List ℕ)) => L.length - 1) :=
      (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 1)).to₂
    have hp : Primrec₂ (fun (_ : Unit) (L : List (List ℕ)) => (L.length - 1).unpair.1) :=
      (Primrec.fst.comp (Primrec.unpair.comp hn)).to₂
    have hq : Primrec₂ (fun (_ : Unit) (L : List (List ℕ)) => (L.length - 1).unpair.2) :=
      (Primrec.snd.comp (Primrec.unpair.comp hn)).to₂
    have hrc : Primrec₂ redexCode := by
      unfold redexCode
      have hp1 : Primrec (fun x : ℕ × ℕ => (x.1 - 1).unpair) :=
        Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))
      have hp2 : Primrec (fun x : ℕ × ℕ => ((x.1 - 1).unpair.1 - 1).unpair) :=
        Primrec.unpair.comp (Primrec.nat_sub.comp (Primrec.fst.comp hp1) (Primrec.const 1))
      refine Primrec.ite ?_ ?_ (Primrec.const [])
      · refine PrimrecPred.and ?_ (PrimrecPred.and ?_ ?_)
        · exact PrimrecPred.not (Primrec.eq.comp Primrec.fst (Primrec.const 0))
        · exact PrimrecPred.not (Primrec.eq.comp (Primrec.fst.comp hp1) (Primrec.const 0))
        · exact Primrec.eq.comp (Primrec.fst.comp hp2) (Primrec.const 0)
      · refine Primrec.list_cons.comp ?_ (Primrec.const [])
        refine Primrec.succ.comp (Primrec₂.natPair.comp ?_ ?_)
        · exact Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.snd.comp hp2) Primrec.snd)
        · exact Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.snd.comp hp1) Primrec.snd)
    unfold body
    refine Primrec.list_append.comp₂ (Primrec.list_append.comp₂ ?_ ?_) (hrc.comp₂ hp hq)
    · refine Primrec.list_map ((Primrec.list_getD []).comp Primrec.snd hp) ?_
      exact (Primrec.succ.comp (Primrec₂.natPair.comp Primrec.snd (hq.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))).to₂
    · refine Primrec.list_map ((Primrec.list_getD []).comp Primrec.snd hq) ?_
      exact (Primrec.succ.comp (Primrec₂.natPair.comp (hp.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂
  have := Primrec.nat_strong_rec (fun (_ : Unit) n => reds n) hg (fun _ n => by
    simp [body_spec])
  exact this.comp (Primrec.const ()) Primrec.id

theorem redexCode_enc (a b : STerm) : redexCode (enc a) (enc b) = (redexT a b).map enc := by
  match a with
  | .s => simp [redexCode, redexT, enc]
  | .app .s x => simp [redexCode, redexT, enc]
  | .app (.app .s x) y => simp [redexCode, redexT, enc, Nat.unpair_pair]
  | .app (.app (.app u v) x) y => simp [redexCode, redexT, enc, Nat.unpair_pair]

theorem reds_enc (a : STerm) : reds (enc a) = (redsT a).map enc := by
  induction a with
  | s => simp [enc, reds, redsT]
  | app a b iha ihb =>
    rw [enc, reds]
    simp [Nat.unpair_pair, iha, ihb, redsT, redexCode_enc, enc, Function.comp_def]

def stepL (L : List ℕ) : List ℕ := L ++ L.flatMap reds

def reach (n k : ℕ) : List ℕ := stepL^[k] [n]

theorem reach_succ (n k : ℕ) : reach n (k + 1) = stepL (reach n k) := by
  simp [reach, Function.iterate_succ_apply']

theorem reach_mono {n k k' : ℕ} (h : k ≤ k') {m : ℕ} (hm : m ∈ reach n k) : m ∈ reach n k' := by
  induction h with
  | refl => exact hm
  | step _ ih => rw [reach_succ]; exact List.mem_append_left _ ih

theorem reach_sound {a : STerm} {k m : ℕ} (hm : m ∈ reach (enc a) k) :
    ∃ c, m = enc c ∧ RedStar a c := by
  induction k generalizing m with
  | zero =>
    simp [reach] at hm
    exact ⟨a, hm, .refl⟩
  | succ k ih =>
    rw [reach_succ, stepL, List.mem_append, List.mem_flatMap] at hm
    rcases hm with hm | ⟨m', hm', hm⟩
    · exact ih hm
    · obtain ⟨c, rfl, hc⟩ := ih hm'
      rw [reds_enc, List.mem_map] at hm
      obtain ⟨d, hd, rfl⟩ := hm
      exact ⟨d, rfl, hc.tail (mem_redsT.1 hd)⟩

theorem reach_complete {a c : STerm} (h : RedStar a c) : ∃ k, enc c ∈ reach (enc a) k := by
  induction h with
  | refl => exact ⟨0, by simp [reach]⟩
  | @tail c d _ r ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [reach_succ, stepL, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨enc c, hk, by rw [reds_enc, List.mem_map]; exact ⟨d, mem_redsT.2 r, rfl⟩⟩

def ConvCode (n : ℕ) : Prop := Conv (dec n.unpair.1) (dec n.unpair.2)

def testC (n k : ℕ) : Bool :=
  (reach n.unpair.1 k).any (fun m => (reach n.unpair.2 k).any (fun m' => m == m'))

theorem testC_iff (n : ℕ) : (∃ k, testC n k = true) ↔ ConvCode n := by
  rw [ConvCode, conv_iff_join]
  constructor
  · rintro ⟨k, hk⟩
    simp only [testC, List.any_eq_true, beq_iff_eq] at hk
    obtain ⟨m, hm, m', hm', rfl⟩ := hk
    rw [← enc_dec n.unpair.1] at hm
    rw [← enc_dec n.unpair.2] at hm'
    obtain ⟨c, rfl, hc⟩ := reach_sound hm
    obtain ⟨c', he, hc'⟩ := reach_sound hm'
    cases enc_injective he
    exact ⟨c, hc, hc'⟩
  · rintro ⟨c, h1, h2⟩
    obtain ⟨k1, hk1⟩ := reach_complete h1
    obtain ⟨k2, hk2⟩ := reach_complete h2
    rw [enc_dec] at hk1 hk2
    refine ⟨k1 + k2, ?_⟩
    simp only [testC, List.any_eq_true, beq_iff_eq]
    exact ⟨enc c, reach_mono (by omega) hk1, enc c, reach_mono (by omega) hk2, rfl⟩

theorem stepL_primrec : Primrec stepL :=
  Primrec.list_append.comp Primrec.id
    (Primrec.list_flatMap Primrec.id (reds_primrec.comp Primrec.snd).to₂)

theorem reach_primrec : Primrec₂ reach := by
  have : Primrec fun p : ℕ × ℕ => stepL^[p.2] [p.1] :=
    Primrec.nat_iterate Primrec.snd (Primrec.list_cons.comp Primrec.fst (Primrec.const []))
      (stepL_primrec.comp Primrec.snd).to₂
  exact this.to₂

theorem testC_primrec : Primrec₂ testC := by
  have h1 : Primrec fun p : ℕ × ℕ => reach p.1.unpair.1 p.2 :=
    reach_primrec.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd
  have h2 : Primrec fun p : ℕ × ℕ => reach p.1.unpair.2 p.2 :=
    reach_primrec.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd
  have hp : Primrec fun p : ℕ × ℕ =>
      (reach p.1.unpair.1 p.2).any (fun m => (reach p.1.unpair.2 p.2).any (fun m' => m == m')) :=
    Primrec.list_any h1 (Primrec.list_any (h2.comp Primrec.fst)
      (Primrec.beq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  show Primrec fun p : ℕ × ℕ => testC p.1 p.2
  exact hp

theorem re_of_search {p : ℕ → Prop} (t : ℕ → ℕ → Bool) (ht : Computable₂ t)
    (h : ∀ n, (∃ k, t n k = true) ↔ p n) : REPred p := by
  have hr : Partrec fun n => (Nat.rfind fun k => (t n k : Part Bool)).map (fun _ => ()) :=
    (Partrec.rfind ht.partrec₂).map (Computable.const ()).to₂
  refine hr.of_eq fun n => ?_
  refine Part.ext' ?_ (fun _ _ => rfl)
  rw [← h]
  simp only [Part.map_Dom, Part.assert, Part.some_dom, exists_prop, and_true]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 h
    exact ⟨k, by simpa using Nat.rfind_spec hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨j, hj, _⟩ := Nat.rfind_min' (p := fun k => t n k) hk
    exact Part.dom_iff_mem.2 ⟨j, hj⟩

theorem convCode_re : REPred ConvCode :=
  re_of_search testC testC_primrec.to_comp testC_iff

theorem goal_iff_not_conv_re : Goal ↔ REPred fun n => ¬ ConvCode n := by
  rw [goal_iff_computablePred, ComputablePred.computable_iff_re_compl_re']
  exact ⟨fun h => h.2, fun h => ⟨convCode_re, h⟩⟩

theorem goal_of_separator (sep : ℕ → ℕ → Bool) (hs : Computable₂ sep)
    (sound : ∀ n d, sep n d = true → ¬ ConvCode n)
    (complete : ∀ n, ¬ ConvCode n → ∃ d, sep n d = true) : Goal :=
  goal_iff_not_conv_re.2 (re_of_search sep hs fun n =>
    ⟨fun ⟨d, hd⟩ => sound n d hd, complete n⟩)

theorem red_s_inv {t : STerm} (h : Red .s t) : False := by cases h

theorem red_to_s {t : STerm} (h : Red t .s) : False := by cases h

theorem red_Sx_inv {x t : STerm} (h : Red (.app .s x) t) : ∃ x', t = .app .s x' ∧ Red x x' := by
  cases h with
  | appL h => cases h
  | appR h => exact ⟨_, rfl, h⟩

theorem red_Sxy_inv {x y t : STerm} (h : Red (.app (.app .s x) y) t) :
    ∃ x' y', t = .app (.app .s x') y' ∧ RedStar x x' ∧ RedStar y y' := by
  cases h with
  | appL h =>
    obtain ⟨x', rfl, hx⟩ := red_Sx_inv h
    exact ⟨x', y, rfl, .single hx, .refl⟩
  | appR h => exact ⟨x, _, rfl, .refl, .single h⟩

theorem redStar_s_inv {t : STerm} (h : RedStar .s t) : t = .s := by
  induction h with
  | refl => rfl
  | tail _ r ih => subst ih; exact (red_s_inv r).elim

theorem redStar_Sx_inv {x t : STerm} (h : RedStar (.app .s x) t) :
    ∃ x', t = .app .s x' ∧ RedStar x x' := by
  induction h with
  | refl => exact ⟨x, rfl, .refl⟩
  | tail _ r ih =>
    obtain ⟨x', rfl, hx⟩ := ih
    obtain ⟨x'', rfl, hx'⟩ := red_Sx_inv r
    exact ⟨x'', rfl, hx.tail hx'⟩

theorem redStar_Sxy_inv {x y t : STerm} (h : RedStar (.app (.app .s x) y) t) :
    ∃ x' y', t = .app (.app .s x') y' ∧ RedStar x x' ∧ RedStar y y' := by
  induction h with
  | refl => exact ⟨x, y, rfl, .refl, .refl⟩
  | tail _ r ih =>
    obtain ⟨x', y', rfl, hx, hy⟩ := ih
    obtain ⟨x'', y'', rfl, hx', hy'⟩ := red_Sxy_inv r
    exact ⟨x'', y'', rfl, hx.trans hx', hy.trans hy'⟩

theorem conv_s_iff {P : STerm} : Conv P .s ↔ P = .s := by
  constructor
  · intro h
    obtain ⟨c, h1, h2⟩ := conv_iff_join.1 h
    rw [redStar_s_inv h2] at h1
    cases h1 with
    | refl => rfl
    | tail _ r => exact (red_to_s r).elim
  · rintro rfl; exact .refl _

theorem conv_Sx_iff {x a : STerm} : Conv (.app .s x) (.app .s a) ↔ Conv x a := by
  constructor
  · intro h
    obtain ⟨c, h1, h2⟩ := conv_iff_join.1 h
    obtain ⟨x', rfl, hx⟩ := redStar_Sx_inv h1
    obtain ⟨a', he, ha⟩ := redStar_Sx_inv h2
    cases he
    exact conv_of_join hx ha
  · intro h; exact conv_appR h

theorem conv_Sxy_iff {x y a b : STerm} :
    Conv (.app (.app .s x) y) (.app (.app .s a) b) ↔ Conv x a ∧ Conv y b := by
  constructor
  · intro h
    obtain ⟨c, h1, h2⟩ := conv_iff_join.1 h
    obtain ⟨x', y', rfl, hx, hy⟩ := redStar_Sxy_inv h1
    obtain ⟨a', b', he, ha, hb⟩ := redStar_Sxy_inv h2
    cases he
    exact ⟨conv_of_join hx ha, conv_of_join hy hb⟩
  · rintro ⟨h1, h2⟩; exact conv_app (conv_appR h1) h2

theorem nf_of_reds_nil {c : STerm} (h : reds (enc c) = []) : NF c := by
  intro d r
  rw [reds_enc, List.map_eq_nil_iff] at h
  have := mem_redsT.2 r
  rw [h] at this
  simp at this

theorem reds_nil_of_nf {c : STerm} (h : NF c) : reds (enc c) = [] := by
  rw [reds_enc, List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
  intro d hd
  exact h d (mem_redsT.1 hd)

def sepNF (n d : ℕ) : Bool :=
  (reach n.unpair.1 d).any (fun m => (reds m).isEmpty &&
    (reach n.unpair.2 d).any (fun m' => (reds m').isEmpty && !(m == m')))

theorem sepNF_primrec : Primrec₂ sepNF := by
  have h1 : Primrec fun p : ℕ × ℕ => reach p.1.unpair.1 p.2 :=
    reach_primrec.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd
  have h2 : Primrec fun p : ℕ × ℕ => reach p.1.unpair.2 p.2 :=
    reach_primrec.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd
  have hE : Primrec fun m : ℕ => (reds m).isEmpty :=
    (Primrec.beq.comp (Primrec.list_length.comp reds_primrec) (Primrec.const 0)).of_eq
      fun m => by cases reds m <;> simp
  have hp : Primrec fun p : ℕ × ℕ =>
      (reach p.1.unpair.1 p.2).any (fun m => (reds m).isEmpty &&
        (reach p.1.unpair.2 p.2).any (fun m' => (reds m').isEmpty && !(m == m'))) :=
    Primrec.list_any h1 (Primrec.and.comp (hE.comp Primrec.snd)
      (Primrec.list_any (h2.comp Primrec.fst)
        (Primrec.and.comp (hE.comp Primrec.snd)
          (Primrec.not.comp (Primrec.beq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂)).to₂
  show Primrec fun p : ℕ × ℕ => sepNF p.1 p.2
  exact hp

theorem sepNF_sound {n d : ℕ} (h : sepNF n d = true) : ¬ ConvCode n := by
  simp only [sepNF, List.any_eq_true, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h
  obtain ⟨m, hm, hmE, m', hm', hm'E, hne⟩ := h
  rw [← enc_dec n.unpair.1] at hm
  rw [← enc_dec n.unpair.2] at hm'
  obtain ⟨c, rfl, hc⟩ := reach_sound hm
  obtain ⟨c', rfl, hc'⟩ := reach_sound hm'
  intro hconv
  have h1 : Conv c c' :=
    .trans (.symm (conv_of_reflTransGen hc)) (.trans hconv (conv_of_reflTransGen hc'))
  exact hne (congrArg enc ((conv_nf_iff (nf_of_reds_nil hmE) (nf_of_reds_nil hm'E)).1 h1))

theorem sepNF_complete {n : ℕ} {u v : STerm} (hu : RedStar (dec n.unpair.1) u) (hu' : NF u)
    (hv : RedStar (dec n.unpair.2) v) (hv' : NF v) (hn : ¬ ConvCode n) :
    ∃ d, sepNF n d = true := by
  obtain ⟨k1, hk1⟩ := reach_complete hu
  obtain ⟨k2, hk2⟩ := reach_complete hv
  rw [enc_dec] at hk1 hk2
  refine ⟨k1 + k2, ?_⟩
  simp only [sepNF, List.any_eq_true, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true',
    beq_eq_false_iff_ne]
  refine ⟨enc u, reach_mono (by omega) hk1, reds_nil_of_nf hu', enc v, reach_mono (by omega) hk2,
    reds_nil_of_nf hv', fun he => hn ?_⟩
  cases enc_injective he
  exact .trans (conv_of_reflTransGen hu) (.symm (conv_of_reflTransGen hv))

inductive HEval : STerm → STerm → Prop
  | s : HEval .s .s
  | nullary {f z : STerm} : HEval f .s → HEval (.app f z) (.app .s z)
  | unary {f x z : STerm} : HEval f (.app .s x) → HEval (.app f z) (.app (.app .s x) z)
  | jump {f x y z v : STerm} : HEval f (.app (.app .s x) y) →
      HEval (.app (.app x z) (.app y z)) v → HEval (.app f z) v

def IsHead (V : STerm) : Prop :=
  V = .s ∨ (∃ x, V = .app .s x) ∨ ∃ x y, V = .app (.app .s x) y

theorem HEval.isHead {t V : STerm} (h : HEval t V) : IsHead V := by
  induction h with
  | s => exact Or.inl rfl
  | nullary _ _ => exact Or.inr (Or.inl ⟨_, rfl⟩)
  | unary _ _ => exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  | jump _ _ _ ih => exact ih

theorem HEval.deterministic {t V W : STerm} (h1 : HEval t V) (h2 : HEval t W) : V = W := by
  induction h1 generalizing W with
  | s => cases h2; rfl
  | nullary h ih =>
    cases h2 with
    | nullary h' => rfl
    | unary h' => cases ih h'
    | jump h' _ => cases ih h'
  | unary h ih =>
    cases h2 with
    | nullary h' => cases ih h'
    | unary h' => cases ih h'; rfl
    | jump h' _ => cases ih h'
  | jump h hv ih ihv =>
    cases h2 with
    | nullary h' => cases ih h'
    | unary h' => cases ih h'
    | jump h' hv' => cases ih h'; exact ihv hv'

theorem HEval.redStar {t V : STerm} (h : HEval t V) : RedStar t V := by
  induction h with
  | s => exact .refl
  | nullary _ ih => exact ih.appL
  | unary _ ih => exact ih.appL
  | jump _ _ ih1 ih2 =>
    exact (RedStar.appL ih1).trans (Relation.ReflTransGen.head (Red.redex _ _ _) ih2)

theorem heval_head {V : STerm} (h : IsHead V) : HEval V V := by
  rcases h with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
  · exact .s
  · exact .nullary .s
  · exact .unary (.nullary .s)

theorem par_to_s {t : STerm} (h : Par t .s) : t = .s := by cases h; rfl

theorem par_to_Sx {t x : STerm} (h : Par t (.app .s x)) : ∃ x0, t = .app .s x0 ∧ Par x0 x := by
  cases h with
  | app h1 h2 => rw [par_to_s h1]; exact ⟨_, rfl, h2⟩

theorem par_head_to_Sxy {V0 x y : STerm} (hV : IsHead V0) (h : Par V0 (.app (.app .s x) y)) :
    ∃ x0 y0, V0 = .app (.app .s x0) y0 ∧ Par x0 x ∧ Par y0 y := by
  rcases hV with rfl | ⟨x0, rfl⟩ | ⟨x0, y0, rfl⟩
  · cases h
  · cases h with
    | app h1 _ => cases h1
  · obtain ⟨x', y', he, hx, hy⟩ := par_Sxy_inv h
    cases he
    exact ⟨x0, y0, rfl, hx, hy⟩

theorem heval_backward {b V : STerm} (h : HEval b V) :
    ∀ a, Par a b → ∃ V', HEval a V' ∧ Par V' V := by
  induction h with
  | s => intro a ha; rw [par_to_s ha]; exact ⟨_, .s, .s⟩
  | @nullary f z hf ihf =>
    have app_case : ∀ f0 z0, Par f0 f → Par z0 z →
        ∃ V', HEval (.app f0 z0) V' ∧ Par V' (.app .s z) := by
      intro f0 z0 h1 h2
      obtain ⟨V0, hV0, hp⟩ := ihf f0 h1
      rw [par_to_s hp] at hV0
      exact ⟨_, .nullary hV0, .app .s h2⟩
    intro a ha
    cases ha with
    | app h1 h2 => exact app_case _ _ h1 h2
    | redex hx hy hz =>
      obtain ⟨V', hV', hp⟩ := app_case _ _ (.app hx hz) (.app hy hz)
      exact ⟨V', .jump (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))) hV', hp⟩
  | @unary f x z hf ihf =>
    have app_case : ∀ f0 z0, Par f0 f → Par z0 z →
        ∃ V', HEval (.app f0 z0) V' ∧ Par V' (.app (.app .s x) z) := by
      intro f0 z0 h1 h2
      obtain ⟨V0, hV0, hp⟩ := ihf f0 h1
      obtain ⟨x0, rfl, hx⟩ := par_to_Sx hp
      exact ⟨_, .unary hV0, .app (.app .s hx) h2⟩
    intro a ha
    cases ha with
    | app h1 h2 => exact app_case _ _ h1 h2
    | redex hx hy hz =>
      obtain ⟨V', hV', hp⟩ := app_case _ _ (.app hx hz) (.app hy hz)
      exact ⟨V', .jump (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))) hV', hp⟩
  | @jump f x y z v hf hv ihf ihv =>
    have app_case : ∀ f0 z0, Par f0 f → Par z0 z →
        ∃ V', HEval (.app f0 z0) V' ∧ Par V' v := by
      intro f0 z0 h1 h2
      obtain ⟨V0, hV0, hp⟩ := ihf f0 h1
      obtain ⟨x0, y0, rfl, hx, hy⟩ := par_head_to_Sxy hV0.isHead hp
      obtain ⟨V', hV', hp'⟩ := ihv _ (.app (.app hx h2) (.app hy h2))
      exact ⟨V', .jump hV0 hV', hp'⟩
    intro a ha
    cases ha with
    | app h1 h2 => exact app_case _ _ h1 h2
    | redex hx hy hz =>
      obtain ⟨V', hV', hp⟩ := app_case _ _ (.app hx hz) (.app hy hz)
      exact ⟨V', .jump (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))) hV', hp⟩

theorem heval_backward_star {a b V : STerm} (hab : RedStar a b) (h : HEval b V) :
    ∃ V', HEval a V' ∧ RedStar V' V := by
  rw [redStar_iff_parStar] at hab
  induction hab using Relation.ReflTransGen.head_induction_on generalizing V with
  | refl => exact ⟨V, h, .refl⟩
  | head p _ ih =>
    obtain ⟨V1, h1, r1⟩ := ih h
    obtain ⟨V2, h2, p2⟩ := heval_backward h1 _ p
    exact ⟨V2, h2, p2.toRedStar.trans r1⟩

theorem redStar_isHead {V t : STerm} (hV : IsHead V) (h : RedStar V t) : IsHead t := by
  rcases hV with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
  · exact Or.inl (redStar_s_inv h)
  · obtain ⟨x', rfl, _⟩ := redStar_Sx_inv h; exact Or.inr (Or.inl ⟨x', rfl⟩)
  · obtain ⟨x', y', rfl, _, _⟩ := redStar_Sxy_inv h; exact Or.inr (Or.inr ⟨x', y', rfl⟩)

theorem heval_conv {a b V : STerm} (hab : Conv a b) (ha : HEval a V) :
    ∃ W, HEval b W ∧ Conv V W := by
  obtain ⟨c, hac, hbc⟩ := conv_iff_join.1 hab
  obtain ⟨d, hVd, hcd⟩ := confluent ha.redStar hac
  have hd : IsHead d := redStar_isHead ha.isHead hVd
  obtain ⟨W, hW, hWd⟩ := heval_backward_star (hbc.trans hcd) (heval_head hd)
  exact ⟨W, hW, conv_of_join hVd hWd⟩

theorem heval_to_s' {f V : STerm} (h : HEval f V) : V = .s → f = .s := by
  induction h with
  | s => intro _; rfl
  | nullary _ _ => intro hV; cases hV
  | unary _ _ => intro hV; cases hV
  | jump _ _ _ ihv => intro hV; cases ihv hV

theorem heval_to_s {f : STerm} (h : HEval f .s) : f = .s := heval_to_s' h rfl

theorem heval_to_Sx {f V : STerm} (h : HEval f V) : ∀ x, V = .app .s x → f = .app .s x := by
  induction h with
  | s => intro x hx; cases hx
  | nullary hf _ => intro x hx; cases hx; rw [heval_to_s hf]
  | unary _ _ => intro x hx; cases hx
  | jump _ _ _ ihv => intro x hx; cases ihv x hx

def D (f : STerm) : Prop := ∃ b, HEval f (.app (.app .s .s) b)

theorem D_app_of {f z : STerm} (h : f = .app .s .s ∨ (z = .s ∧ D f)) : D (.app f z) := by
  rcases h with rfl | ⟨rfl, b, hb⟩
  · exact ⟨z, .unary (.nullary .s)⟩
  · exact ⟨.app b .s, .jump hb (.unary (.nullary .s))⟩

theorem D_app_imp {t V : STerm} (h : HEval t V) :
    ∀ f z b, t = .app f z → V = .app (.app .s .s) b → f = .app .s .s ∨ (z = .s ∧ D f) := by
  induction h with
  | s => intro f z b ht; cases ht
  | nullary _ _ => intro f z b ht hV; cases hV
  | unary hf _ =>
    intro f z b ht hV
    cases ht; cases hV
    exact Or.inl (heval_to_Sx hf _ rfl)
  | @jump f0 x y z0 v hf hv _ ihv =>
    intro f z b ht hV
    cases ht
    rcases ihv _ _ b rfl hV with hx | ⟨hy, _⟩
    · cases hx
      exact Or.inr ⟨rfl, y, hf⟩
    · cases hy

theorem D_app_iff {f z : STerm} : D (.app f z) ↔ f = .app .s .s ∨ (z = .s ∧ D f) :=
  ⟨fun ⟨b, hb⟩ => D_app_imp hb f z b rfl rfl, D_app_of⟩

def leaves : STerm → ℕ
  | .s => 1
  | .app a b => leaves a + leaves b

theorem leaves_of_heval_SS {t V : STerm} (h : HEval t V) :
    ∀ b, V = .app (.app .s .s) b → leaves t = 2 + leaves b := by
  induction h with
  | s => intro b hV; cases hV
  | nullary _ _ => intro b hV; cases hV
  | unary hf _ =>
    intro b hV
    cases hV
    rw [heval_to_Sx hf _ rfl]
    simp [leaves]
  | @jump f x y z v hf hv ihf _ =>
    intro b hV
    subst hV
    rcases D_app_imp hv _ _ b rfl rfl with hx | ⟨hy, _⟩
    · cases hx
      have hb := HEval.deterministic hv (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩)))
      cases hb
      have := ihf y rfl
      simp [leaves] at this ⊢; omega
    · cases hy

def tower : ℕ → STerm
  | 0 => .s
  | k + 1 => .app .s (tower k)

def qseq (a c : STerm) : ℕ → STerm
  | 0 => a
  | 1 => c
  | r + 2 => .app (qseq a c r) (qseq a c (r + 1))

theorem qseq_shift (a c : STerm) (r : ℕ) : qseq a c (r + 1) = qseq c (.app a c) r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 => rfl
    | 1 => rfl
    | r + 2 =>
      show STerm.app (qseq a c (r + 1)) (qseq a c (r + 2)) =
        STerm.app (qseq c (.app a c) r) (qseq c (.app a c) (r + 1))
      rw [ih r (by omega), ih (r + 1) (by omega)]

theorem heval_tower (k : ℕ) : ∀ b z : STerm,
    HEval (.app (.app (.app .s (tower k)) b) z)
      (.app (.app .s (qseq z (.app b z) k)) (qseq z (.app b z) (k + 1))) := by
  induction k with
  | zero =>
    intro b z
    exact .jump (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))) (.unary (.nullary .s))
  | succ k ih =>
    intro b z
    have := ih z (.app b z)
    rw [← qseq_shift z (.app b z) k, ← qseq_shift z (.app b z) (k + 1)] at this
    exact .jump (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))) this

def IsTower (t : STerm) : Prop := ∃ k, t = tower k

inductive RSuf (z : STerm) : STerm → Prop
  | refl : RSuf z z
  | app {p x : STerm} : RSuf z x → RSuf z (.app p x)

theorem RSuf.of_app {y z x : STerm} (h : RSuf (.app y z) x) : RSuf z x := by
  induction h with
  | refl => exact .app .refl
  | app _ ih => exact .app ih

theorem RSuf.isTower {z x : STerm} (h : RSuf z x) : ∀ k, x = tower k → IsTower z := by
  induction h with
  | refl => intro k hk; exact ⟨k, hk⟩
  | @app p x _ ih =>
    intro k hk
    cases k with
    | zero => cases hk
    | succ j => cases hk; exact ih j rfl

theorem app_isTower {p x : STerm} (h : IsTower (.app p x)) : IsTower x := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => cases hk
  | succ j => cases hk; exact ⟨j, rfl⟩

theorem jump_shape {t V : STerm} (h : HEval t V) :
    ∀ a b c, t = .app (.app a c) (.app b c) → ∃ x p, V = .app (.app .s x) (.app p x) ∧ RSuf c x := by
  induction h with
  | s => intro a b c ht; cases ht
  | nullary hf _ => intro a b c ht; cases ht; cases heval_to_s hf
  | unary hf _ =>
    intro a b c ht
    injection ht with h1 h2
    subst h1 h2
    cases heval_to_Sx hf _ rfl
    exact ⟨_, _, rfl, .refl⟩
  | @jump f x y z v hf hv ihf ihv =>
    intro a b c ht
    injection ht with h1 h2
    subst h1 h2
    obtain ⟨x', p, hV, hs⟩ := ihv x y (.app b c) rfl
    exact ⟨x', p, hV, hs.of_app⟩

theorem wide_wide_head {u v V : STerm} (h : HEval (.app u v) V) (hu : ¬ IsTower u)
    (hv : ¬ IsTower v) : ∃ x y, V = .app (.app .s x) y ∧ ¬ IsTower x ∧ ¬ IsTower y := by
  cases h with
  | nullary hf => exact absurd ⟨0, heval_to_s hf⟩ hu
  | unary hf =>
    rename_i x
    cases heval_to_Sx hf _ rfl
    refine ⟨x, v, rfl, fun ⟨k, hk⟩ => hu ⟨k + 1, by rw [hk]; rfl⟩, hv⟩
  | jump hf hj =>
    obtain ⟨x, p, rfl, hs⟩ := jump_shape hj _ _ _ rfl
    have hx : ¬ IsTower x := fun ⟨k, hk⟩ => hv (hs.isTower k hk)
    exact ⟨x, _, rfl, hx, fun h => hx (app_isTower h)⟩

theorem three_wide_no_head {t V : STerm} (h : HEval t V) :
    ∀ u v w, t = .app (.app u v) w → ¬ IsTower u → ¬ IsTower v → ¬ IsTower w → False := by
  induction h with
  | s => intro u v w ht; cases ht
  | nullary hf _ => intro u v w ht; cases ht; cases heval_to_s hf
  | unary hf _ =>
    intro u v w ht hu _ _
    injection ht with h1 h2
    subst h1 h2
    cases heval_to_Sx hf _ rfl
    exact hu ⟨0, rfl⟩
  | @jump f x y z v hf hv _ ihv =>
    intro u v' w ht hu hv' hw
    injection ht with h1 h2
    subst h1 h2
    obtain ⟨x', y', he, hx', hy'⟩ := wide_wide_head hf hu hv'
    injection he with e1 e2
    injection e1 with _ e3
    subst e2 e3
    exact ihv _ _ _ rfl hx' hw (fun h => hw (app_isTower h))

def Ready (f : STerm) : Prop :=
  f = .s ∨ (∃ x, f = .app .s x) ∨ ∃ k b, HEval f (.app (.app .s (tower k)) b)

theorem has_head_of_ready {f z : STerm} (h : Ready f) : ∃ V, HEval (.app f z) V := by
  rcases h with rfl | ⟨x, rfl⟩ | ⟨k, b, hb⟩
  · exact ⟨_, .nullary .s⟩
  · exact ⟨_, .unary (.nullary .s)⟩
  · cases k with
    | zero => exact ⟨_, .jump hb (.unary (.nullary .s))⟩
    | succ k => exact ⟨_, .jump hb (heval_tower k z (.app b z))⟩

theorem ready_of_has_head {f z V : STerm} (hz : ¬ IsTower z) (h : HEval (.app f z) V) : Ready f := by
  cases h with
  | nullary hf => exact Or.inl (heval_to_s hf)
  | unary hf => exact Or.inr (Or.inl ⟨_, heval_to_Sx hf _ rfl⟩)
  | @jump _ x y _ _ hf hv =>
    by_cases hx : IsTower x
    · obtain ⟨k, rfl⟩ := hx
      exact Or.inr (Or.inr ⟨k, y, hf⟩)
    · exact (three_wide_no_head hv x z (.app y z) rfl hx hz
        (fun h => hz (app_isTower h))).elim

theorem has_head_iff_ready {f z : STerm} (hz : ¬ IsTower z) :
    (∃ V, HEval (.app f z) V) ↔ Ready f :=
  ⟨fun ⟨_, h⟩ => ready_of_has_head hz h, has_head_of_ready⟩

theorem ready_app_iff {f z : STerm} (hz : ¬ IsTower z) : Ready (.app f z) ↔ IsTower f := by
  constructor
  · rintro (h | ⟨x, h⟩ | ⟨k, b, h⟩)
    · cases h
    · cases h; exact ⟨0, rfl⟩
    · cases h with
      | unary hf => exact ⟨k + 1, by rw [heval_to_Sx hf _ rfl]; rfl⟩
      | jump hf hv =>
        obtain ⟨x, p, he, hs⟩ := jump_shape hv _ _ _ rfl
        injection he with e1 _
        injection e1 with _ e3
        exact (hz (hs.isTower k e3.symm)).elim
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => exact Or.inr (Or.inl ⟨z, rfl⟩)
    | succ k => exact Or.inr (Or.inr ⟨k, z, .unary (.nullary .s)⟩)

theorem ready_app_tower_iff {f z : STerm} (hz : IsTower z) :
    Ready (.app f z) ↔ IsTower f ∨ D f ∨
      ∃ p, HEval f (.app (.app .s p) .s) ∧ Ready (.app (.app p z) (.app .s z)) := by
  constructor
  · rintro (h | ⟨x, h⟩ | ⟨k, b, h⟩)
    · cases h
    · cases h; exact Or.inl ⟨0, rfl⟩
    · cases h with
      | unary hf => exact Or.inl ⟨k + 1, by rw [heval_to_Sx hf _ rfl]; rfl⟩
      | @jump _ a b' _ _ hf hv =>
        by_cases hb : b' = .s
        · subst hb
          exact Or.inr (Or.inr ⟨a, hf, Or.inr (Or.inr ⟨k, b, hv⟩)⟩)
        · have hbz : ¬ IsTower (.app b' z) := by
            rintro ⟨j, hj⟩
            cases j with
            | zero => cases hj
            | succ j => cases hj; exact hb rfl
          have := (ready_app_iff hbz).1 (Or.inr (Or.inr ⟨k, b, hv⟩))
          obtain ⟨j, hj⟩ := this
          cases j with
          | zero => cases hj
          | succ j =>
            injection hj with e1 _
            subst e1
            exact Or.inr (Or.inl ⟨b', hf⟩)
  · rintro (⟨k, rfl⟩ | ⟨b, hb⟩ | ⟨p, hp, hr⟩)
    · cases k with
      | zero => exact Or.inr (Or.inl ⟨z, rfl⟩)
      | succ k => exact Or.inr (Or.inr ⟨k, z, .unary (.nullary .s)⟩)
    · obtain ⟨k, rfl⟩ := hz
      exact Or.inr (Or.inr ⟨k, .app b (tower k), .jump hb (.unary (.nullary .s))⟩)
    · rcases hr with h | ⟨x, h⟩ | ⟨k, b, h⟩
      · cases h
      · cases h
      · exact Or.inr (Or.inr ⟨k, b, .jump hp h⟩)

theorem tower_child_claim {a b z x y : STerm}
    (h : HEval (.app (.app a z) (.app b z)) (.app (.app .s x) y)) (hx : IsTower x) :
    IsTower z ∧ ∃ p, y = .app p x := by
  obtain ⟨x', p, he, hs⟩ := jump_shape h a b z rfl
  injection he with e1 e2
  injection e1 with _ e3
  subst e3 e2
  obtain ⟨k, hk⟩ := hx
  exact ⟨hs.isTower k hk, p, rfl⟩

theorem ss_child_claim {a b z y : STerm}
    (h : HEval (.app (.app a z) (.app b z)) (.app (.app .s .s) y)) : a = .s ∧ z = .s := by
  rcases D_app_imp h _ _ y rfl rfl with he | ⟨hb, _⟩
  · injection he with e1 e2
    exact ⟨e1, e2⟩
  · cases hb

theorem p_tower_claim {t V : STerm} (h : HEval t V) :
    ∀ a b z x y, t = .app (.app a z) (.app b z) → V = .app (.app .s x) y → IsTower x →
      a ≠ .s → z ≠ .s → ∃ p, y = .app p x ∧ IsTower p := by
  induction h with
  | s => intro a b z x y ht; cases ht
  | nullary hf _ =>
    intro a b z x y ht
    injection ht with h1 _
    subst h1
    cases heval_to_s hf
  | unary hf _ =>
    intro a b z x y ht _ _ ha
    injection ht with h1 _
    subst h1
    have := heval_to_Sx hf _ rfl
    injection this with e1 _
    exact (ha e1).elim
  | @jump f u v w V hf hv _ ihv =>
    intro a b z x y ht hV hx ha hz
    injection ht with h1 h2
    subst h1 h2 hV
    by_cases hu : u = .s
    · subst hu
      rcases D_app_imp hf a z v rfl rfl with haS | ⟨hz', _⟩
      · subst haS
        have hdet := HEval.deterministic hf (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩)))
        injection hdet with _ e
        subst e
        have hdet2 := HEval.deterministic hv (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩)))
        injection hdet2 with e1 e2
        injection e1 with _ e3
        subst e2 e3
        refine ⟨_, rfl, ?_⟩
        exact (tower_child_claim (.jump hf hv) hx).1
      · exact (hz hz').elim
    · exact ihv u v (.app b z) x y rfl rfl hx hu (by intro h; cases h)

theorem leaves_pos : ∀ t : STerm, 0 < leaves t
  | .s => by simp [leaves]
  | .app a b => by have := leaves_pos a; simp [leaves]; omega

def RStep (y t : STerm) : Prop := ∃ x, HEval t (.app (.app .s x) y) ∧ IsTower x

theorem tower_acc (k : ℕ) : Acc RStep (tower k) := by
  refine Acc.intro _ fun y ⟨x, h, _⟩ => ?_
  cases k with
  | zero => cases h
  | succ k =>
    have := HEval.deterministic h (heval_head (Or.inr (Or.inl ⟨tower k, rfl⟩)))
    cases this

theorem towerprod_acc (k j : ℕ) : Acc RStep (.app (tower k) (tower j)) := by
  refine Acc.intro _ fun y ⟨x, h, _⟩ => ?_
  cases k with
  | zero =>
    have := HEval.deterministic h (heval_head (Or.inr (Or.inl ⟨tower j, rfl⟩)))
    cases this
  | succ k =>
    have := HEval.deterministic h (heval_head (Or.inr (Or.inr ⟨tower k, tower j, rfl⟩)))
    injection this with _ e
    subst e
    exact tower_acc j

theorem acc_tower_arg (z : STerm) (hzt : IsTower z) (hz : z ≠ .s) :
    ∀ n f, leaves f ≤ n → Acc RStep (.app f z) := by
  obtain ⟨j, rfl⟩ := hzt
  intro n
  induction n with
  | zero => intro f hf; have := leaves_pos f; omega
  | succ n ih =>
    intro f hf
    refine Acc.intro _ fun y ⟨x, h, hx⟩ => ?_
    cases h with
    | unary _ => exact tower_acc j
    | @jump _ a b _ _ hfh hv =>
      by_cases ha : a = .s
      · subst ha
        have := HEval.deterministic hv (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩)))
        injection this with _ e
        subst e
        have hl := leaves_of_heval_SS hfh b rfl
        exact ih b (by omega)
      · obtain ⟨p, rfl, ⟨k, rfl⟩⟩ := p_tower_claim hv a b _ x y rfl rfl hx ha hz
        obtain ⟨i, rfl⟩ := hx
        exact towerprod_acc k i

theorem acc_S_arg : ∀ n f, leaves f ≤ n → Acc RStep (.app f .s) := by
  intro n
  induction n with
  | zero => intro f hf; have := leaves_pos f; omega
  | succ n ih =>
    intro f hf
    refine Acc.intro _ fun y ⟨x, h, hx⟩ => ?_
    cases h with
    | unary _ => exact tower_acc 0
    | @jump _ a b _ _ hfh hv =>
      by_cases ha : a = .s
      · subst ha
        have := HEval.deterministic hv (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩)))
        injection this with _ e
        subst e
        have hl := leaves_of_heval_SS hfh b rfl
        exact ih b (by omega)
      · obtain ⟨_, p, rfl⟩ := tower_child_claim hv hx
        have hxs : x ≠ .s := by
          rintro rfl
          exact ha (ss_child_claim hv).1
        exact acc_tower_arg x hx hxs _ p le_rfl

theorem rstep_wf : WellFounded RStep := by
  refine ⟨fun t => ?_⟩
  induction t with
  | s => exact Acc.intro _ fun y ⟨x, h, _⟩ => by cases h
  | app f z _ ihz =>
    by_cases hzt : IsTower z
    · obtain ⟨j, rfl⟩ := hzt
      cases j with
      | zero => exact acc_S_arg _ f le_rfl
      | succ j => exact acc_tower_arg _ ⟨j + 1, rfl⟩ (by intro h; cases h) _ f le_rfl
    · refine Acc.intro _ fun y ⟨x, h, hx⟩ => ?_
      cases h with
      | unary _ => exact ihz
      | jump _ hv =>
        obtain ⟨x', p, he, hs⟩ := jump_shape hv _ _ _ rfl
        injection he with e1 _
        injection e1 with _ e3
        subst e3
        obtain ⟨k, hk⟩ := hx
        exact (hzt (hs.isTower k hk)).elim

def T2 : STerm := .app .s .s

def G : ℕ → STerm
  | 0 => .app (.app .s T2) T2
  | m + 1 => .app T2 (G m)

def Z (m n : ℕ) : STerm := .app (G m) (G n)

theorem heval_Z_succ (m n : ℕ) : HEval (Z (m + 1) n) (.app (.app .s (G n)) (Z m n)) :=
  .jump (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))) (.unary (.nullary .s))

theorem heval_Z_zero (n : ℕ) : HEval (Z 0 n) (.app (.app .s (G (n + 1))) (Z n (n + 1))) :=
  .jump (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))) (heval_Z_succ n (n + 1))

def RayStep (y t : STerm) : Prop := ∃ x, HEval t (.app (.app .s x) y)

theorem Z_rayStep (m n : ℕ) : ∃ m' n', RayStep (Z m' n') (Z m n) := by
  cases m with
  | zero => exact ⟨n, n + 1, _, heval_Z_zero n⟩
  | succ m => exact ⟨m, n, _, heval_Z_succ m n⟩

theorem not_acc_Z {t : STerm} (h : Acc RayStep t) : ∀ m n, t ≠ Z m n := by
  induction h with
  | intro t _ ih =>
    intro m n ht
    subst ht
    obtain ⟨m', n', hs⟩ := Z_rayStep m n
    exact ih _ hs m' n' rfl

theorem rayStep_not_wf : ¬ WellFounded RayStep :=
  fun h => not_acc_Z (h.apply (Z 0 0)) 0 0 rfl

deriving instance DecidableEq for STerm

def HasHead (t : STerm) : Prop := ∃ V, HEval t V

theorem heval_s_iff {V : STerm} : HEval .s V ↔ V = .s := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .s

theorem jump_iff {f a b z V : STerm} (hf : HEval f (.app (.app .s a) b)) :
    HEval (.app f z) V ↔ HEval (.app (.app a z) (.app b z)) V := by
  constructor
  · intro h
    cases h with
    | nullary h' => cases HEval.deterministic hf h'
    | unary h' => cases HEval.deterministic hf h'
    | jump h' hv =>
      have := HEval.deterministic hf h'
      injection this with e1 e2
      injection e1 with _ e3
      subst e2 e3
      exact hv
  · intro h; exact .jump hf h

theorem hasHead_of_app {f z : STerm} (h : HasHead (.app f z)) : HasHead f := by
  obtain ⟨V, h⟩ := h
  cases h with
  | nullary h' => exact ⟨_, h'⟩
  | unary h' => exact ⟨_, h'⟩
  | jump h' _ => exact ⟨_, h'⟩

theorem heval_SpS_iff {f p : STerm} : HEval f (.app (.app .s p) .s) ↔ f = .app (.app .s p) .s := by
  constructor
  · intro h
    cases h with
    | unary h' => rw [heval_to_Sx h' _ rfl]
    | jump _ hv =>
      obtain ⟨x, q, he, _⟩ := jump_shape hv _ _ _ rfl
      injection he with _ e2
      cases e2
  · rintro rfl; exact heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))

theorem not_tower_app {b z : STerm} (h : ¬ (b = .s ∧ IsTower z)) : ¬ IsTower (.app b z) := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => cases hk
  | succ k => cases hk; exact h ⟨rfl, k, rfl⟩

theorem hasHead_jump_wide {f a b z : STerm} (hf : HEval f (.app (.app .s a) b))
    (hb : ¬ (b = .s ∧ IsTower z)) : HasHead (.app f z) ↔ Ready (.app a z) := by
  rw [← has_head_iff_ready (not_tower_app hb)]
  exact ⟨fun ⟨V, h⟩ => ⟨V, (jump_iff hf).1 h⟩, fun ⟨V, h⟩ => ⟨V, (jump_iff hf).2 h⟩⟩

theorem hasHead_SaS_tower {a z : STerm} (hz : IsTower z) (hzs : z ≠ .s) :
    HasHead (.app (.app (.app .s a) .s) z) ↔
      HasHead (.app a z) ∧ ∀ c d, HEval (.app a z) (.app (.app .s c) d) → Ready (.app c (.app .s z)) := by
  have hj : HasHead (.app (.app (.app .s a) .s) z) ↔ HasHead (.app (.app a z) (.app .s z)) :=
    ⟨fun ⟨V, h⟩ => ⟨V, (jump_iff (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩)))).1 h⟩,
     fun ⟨V, h⟩ => ⟨V, (jump_iff (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩)))).2 h⟩⟩
  rw [hj]
  have hSz : IsTower (.app .s z) := by obtain ⟨k, rfl⟩ := hz; exact ⟨k + 1, rfl⟩
  constructor
  · intro h
    refine ⟨hasHead_of_app h, fun c d hcd => ?_⟩
    have hd : ¬ (d = .s ∧ IsTower (.app .s z)) := by
      rintro ⟨rfl, _⟩
      have := heval_SpS_iff.1 hcd
      injection this with _ e
      exact hzs e
    exact (hasHead_jump_wide hcd hd).1 h
  · rintro ⟨⟨V, hV⟩, hR⟩
    rcases hV.isHead with rfl | ⟨x, rfl⟩ | ⟨c, d, rfl⟩
    · cases heval_to_s hV
    · cases heval_to_Sx hV _ rfl
      exact ⟨_, .unary (.nullary .s)⟩
    · have hd : ¬ (d = .s ∧ IsTower (.app .s z)) := by
        rintro ⟨rfl, _⟩
        have := heval_SpS_iff.1 hV
        injection this with _ e
        exact hzs e
      exact (hasHead_jump_wide hV hd).2 (hR c d hV)

theorem hasHead_SaS_S {a : STerm} :
    HasHead (.app (.app (.app .s a) .s) .s) ↔ HasHead (.app (.app a .s) (.app .s .s)) :=
  ⟨fun ⟨V, h⟩ => ⟨V, (jump_iff (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩)))).1 h⟩,
   fun ⟨V, h⟩ => ⟨V, (jump_iff (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩)))).2 h⟩⟩

def towerB : STerm → Bool
  | .s => true
  | .app a t => a == .s && towerB t

theorem towerB_iff (t : STerm) : towerB t = true ↔ IsTower t := by
  induction t with
  | s => simp [towerB]; exact ⟨0, rfl⟩
  | app a t _ iht =>
    simp only [towerB, Bool.and_eq_true, beq_iff_eq, iht]
    constructor
    · rintro ⟨rfl, k, rfl⟩; exact ⟨k + 1, rfl⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero => cases hk
      | succ k => cases hk; exact ⟨rfl, k, rfl⟩

def DB : STerm → Bool
  | .s => false
  | .app f z => f == .app .s .s || (z == .s && DB f)

theorem DB_iff (t : STerm) : DB t = true ↔ D t := by
  induction t with
  | s => simp only [DB, Bool.false_eq_true, false_iff]; rintro ⟨b, h⟩; cases h
  | app f z ihf _ =>
    rw [D_app_iff]
    simp [DB, ihf]

theorem ready_app_tower_iff' {f z : STerm} (hz : IsTower z) :
    Ready (.app f z) ↔ IsTower f ∨ D f ∨
      ∃ p, f = .app (.app .s p) .s ∧ Ready (.app (.app p z) (.app .s z)) := by
  rw [ready_app_tower_iff hz]
  simp only [heval_SpS_iff]

def T3 : STerm := .app .s T2

def readyR2 (p : STerm) : Bool := towerB (.app p T2) || DB (.app p T2)

def readyR1 (p z : STerm) : Bool :=
  towerB (.app p z) || DB (.app p z) ||
    (match p, z with
     | .app .s q, .s => readyR2 q
     | _, _ => false)

def ReadyB : STerm → Bool
  | .s => true
  | .app f z =>
    if towerB z then
      towerB f || DB f ||
        (match f with
         | .app (.app .s p) .s => readyR1 p z
         | _ => false)
    else towerB f

theorem readyR2_iff (q : STerm) : readyR2 q = true ↔ Ready (.app (.app q T2) T3) := by
  rw [ready_app_tower_iff' (f := .app q T2) (z := T3) ⟨2, rfl⟩]
  simp only [readyR2, Bool.or_eq_true, towerB_iff, DB_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rintro (h | h | ⟨p, hp, _⟩)
    · exact Or.inl h
    · exact Or.inr h
    · injection hp with _ e; cases e

theorem readyR1_iff (p z : STerm) (hz : IsTower z) :
    readyR1 p z = true ↔ Ready (.app (.app p z) (.app .s z)) := by
  have hSz : IsTower (.app .s z) := by obtain ⟨k, rfl⟩ := hz; exact ⟨k + 1, rfl⟩
  rw [ready_app_tower_iff' hSz]
  simp only [readyR1, Bool.or_eq_true, towerB_iff, DB_iff]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · split at h
      · exact Or.inr (Or.inr ⟨_, rfl, (readyR2_iff _).1 h⟩)
      · cases h
  · rintro (h | h | ⟨q, hq, hr⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · injection hq with e1 e2
      subst e1 e2
      exact Or.inr ((readyR2_iff q).2 hr)

theorem ReadyB_iff (t : STerm) : ReadyB t = true ↔ Ready t := by
  cases t with
  | s => simp [ReadyB]; exact Or.inl rfl
  | app f z =>
    by_cases hz : IsTower z
    · have hzb : towerB z = true := (towerB_iff z).2 hz
      rw [ready_app_tower_iff' hz]
      simp only [ReadyB, hzb, ↓reduceIte, Bool.or_eq_true, towerB_iff, DB_iff]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · split at h
          · exact Or.inr (Or.inr ⟨_, rfl, (readyR1_iff _ _ hz).1 h⟩)
          · cases h
      · rintro (h | h | ⟨p, rfl, hr⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ((readyR1_iff _ _ hz).2 hr)
    · have hzb : towerB z = false := by
        cases h : towerB z
        · rfl
        · exact absurd ((towerB_iff z).1 h) hz
      rw [ready_app_iff hz]
      simp [ReadyB, hzb, towerB_iff]

def hstep : STerm → Option STerm
  | .s => none
  | .app (.app (.app .s x) y) z => some (.app (.app x z) (.app y z))
  | .app f z => (hstep f).map (fun f' => .app f' z)

theorem hstep_redex (x y z : STerm) :
    hstep (.app (.app (.app .s x) y) z) = some (.app (.app x z) (.app y z)) := by
  simp [hstep]

theorem hstep_app_cases (f : STerm) :
    (∃ x y, f = .app (.app .s x) y) ∨ ∀ z, hstep (.app f z) = (hstep f).map (fun f' => .app f' z) := by
  match f with
  | .s => right; intro z; simp [hstep]
  | .app .s x => right; intro z; simp [hstep]
  | .app (.app .s x) y => left; exact ⟨x, y, rfl⟩
  | .app (.app (.app u v) x) y => right; intro z; simp [hstep]

theorem hstep_head {V : STerm} (h : IsHead V) : hstep V = none := by
  rcases h with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> simp [hstep]

theorem hstep_lift {f f' z : STerm} (h : hstep f = some f') : hstep (.app f z) = some (.app f' z) := by
  rcases hstep_app_cases f with ⟨x, y, rfl⟩ | hc
  · rw [hstep_head (Or.inr (Or.inr ⟨x, y, rfl⟩))] at h; cases h
  · rw [hc, h]; rfl

def HS (t t' : STerm) : Prop := hstep t = some t'

theorem hs_lift {f f' z : STerm} (h : Relation.ReflTransGen HS f f') :
    Relation.ReflTransGen HS (.app f z) (.app f' z) := by
  induction h with
  | refl => exact .refl
  | tail _ r ih => exact .tail ih (hstep_lift r)

theorem heval_hs {t V : STerm} (h : HEval t V) : Relation.ReflTransGen HS t V := by
  induction h with
  | s => exact .refl
  | nullary _ ih => exact hs_lift ih
  | unary _ ih => exact hs_lift ih
  | jump _ _ ih1 ih2 =>
    exact (hs_lift ih1).trans (Relation.ReflTransGen.head (hstep_redex _ _ _) ih2)

theorem hstep_heval {t t' V : STerm} (h : hstep t = some t') (hv : HEval t' V) : HEval t V := by
  induction t generalizing t' V with
  | s => cases h
  | app f z ihf _ =>
    rcases hstep_app_cases f with ⟨x, y, rfl⟩ | hc
    · rw [hstep_redex] at h
      cases h
      exact .jump (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))) hv
    · rw [hc] at h
      cases hf : hstep f with
      | none => rw [hf] at h; cases h
      | some f' =>
        rw [hf] at h
        cases h
        cases hv with
        | nullary h' => exact .nullary (ihf hf h')
        | unary h' => exact .unary (ihf hf h')
        | jump h' h'' => exact .jump (ihf hf h') h''

theorem hstep_none_isHead : ∀ {t : STerm}, hstep t = none → IsHead t
  | .s, _ => Or.inl rfl
  | .app f z, h => by
    rcases hstep_app_cases f with ⟨x, y, rfl⟩ | hc
    · rw [hstep_redex] at h; cases h
    · rw [hc, Option.map_eq_none_iff] at h
      rcases hstep_none_isHead h with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
      · exact Or.inr (Or.inl ⟨z, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, z, rfl⟩)
      · have h1 := hc z
        rw [hstep_redex, h] at h1
        cases h1

def hrun (n : ℕ) (t : STerm) : STerm := (fun u => (hstep u).getD u)^[n] t

def headF (n : ℕ) (t : STerm) : Option STerm :=
  if hstep (hrun n t) = none then some (hrun n t) else none

theorem hrun_succ (n : ℕ) (t : STerm) : hrun (n + 1) t = (hstep (hrun n t)).getD (hrun n t) := by
  simp [hrun, Function.iterate_succ_apply']

theorem hrun_hs (n : ℕ) (t : STerm) : Relation.ReflTransGen HS t (hrun n t) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [hrun_succ]
    cases h : hstep (hrun n t) with
    | none => exact ih
    | some u => exact ih.tail h

theorem headF_sound {n : ℕ} {t V : STerm} (h : headF n t = some V) : HEval t V := by
  unfold headF at h
  split at h
  · rename_i hn
    cases h
    have hp := hrun_hs n t
    have hV := heval_head (hstep_none_isHead hn)
    clear hn
    generalize hrun n t = W at hp hV
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => exact hV
    | head r _ ih => exact hstep_heval r ih
  · cases h

theorem hrun_of_hs {t V : STerm} (h : Relation.ReflTransGen HS t V) (hV : hstep V = none) :
    ∃ N, ∀ n, N ≤ n → hrun n t = V := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨0, fun n _ => ?_⟩
    induction n with
    | zero => rfl
    | succ n ih => rw [hrun_succ, ih (Nat.zero_le _), hV]; rfl
  | @head a b r _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : hrun (m + 1) a = hrun m b := by
      clear hN hn
      induction m with
      | zero => show (hstep a).getD a = b; rw [show hstep a = some b from r]; rfl
      | succ m ihm => rw [hrun_succ, ihm, hrun_succ]
    rw [this, hN m (by omega)]

theorem headF_complete {t V : STerm} (h : HEval t V) : ∃ N, ∀ n, N ≤ n → headF n t = some V := by
  obtain ⟨N, hN⟩ := hrun_of_hs (heval_hs h) (hstep_head h.isHead)
  refine ⟨N, fun n hn => ?_⟩
  simp [headF, hN n hn, hstep_head h.isHead]

def binChildren : STerm → Option (STerm × STerm)
  | .app (.app .s a) b => some (a, b)
  | _ => none

theorem binChildren_some {V a b : STerm} : binChildren V = some (a, b) ↔ V = .app (.app .s a) b := by
  constructor
  · intro h
    match V, h with
    | .app (.app .s a') b', h => simp [binChildren] at h; rw [h.1, h.2]
  · rintro rfl; rfl

theorem binChildren_none {f V z : STerm} (hf : HEval f V) (h : binChildren V = none) :
    HasHead (.app f z) := by
  rcases hf.isHead with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
  · exact ⟨_, .nullary hf⟩
  · exact ⟨_, .unary hf⟩
  · simp [binChildren] at h

def contB (z : STerm) (r : Option Bool) (hd : Option STerm) : Option Bool :=
  match r, hd with
  | some false, _ => some false
  | some true, some V =>
    some (match binChildren V with
      | some (c, _) => ReadyB (.app c (.app .s z))
      | none => true)
  | _, _ => none

def Hf : ℕ → STerm → Option Bool
  | 0, _ => none
  | _ + 1, .s => some true
  | n + 1, .app f z =>
    match Hf n f, headF n f with
    | some false, _ => some false
    | some true, some V =>
      match binChildren V with
      | none => some true
      | some (a, b) =>
        if b = .s ∧ towerB z = true then
          if z = .s then Hf n (.app (.app a .s) (.app .s .s))
          else contB z (Hf n (.app a z)) (headF n (.app a z))
        else some (ReadyB (.app a z))
    | _, _ => none

theorem contB_sound {a z : STerm} {r : Option Bool} {hd : Option STerm} {v : Bool}
    (hr : ∀ w, r = some w → (w = true ↔ HasHead (.app a z)))
    (hh : ∀ W, hd = some W → HEval (.app a z) W)
    (h : contB z r hd = some v) :
    (v = true ↔ HasHead (.app a z) ∧
      ∀ c d, HEval (.app a z) (.app (.app .s c) d) → Ready (.app c (.app .s z))) := by
  unfold contB at h
  split at h
  · cases h
    have := hr false rfl
    simp only [Bool.false_eq_true, false_iff] at this
    simp only [Bool.false_eq_true, false_iff, not_and]
    exact fun h' => absurd h' this
  · rename_i V
    cases h
    have hH := (hr true rfl).1 rfl
    have hV := hh V rfl
    split
    · rename_i c d hcd
      rw [binChildren_some] at hcd
      subst hcd
      rw [ReadyB_iff]
      constructor
      · intro hR
        refine ⟨hH, fun c' d' h' => ?_⟩
        have := HEval.deterministic hV h'
        injection this with e1 _
        injection e1 with _ e2
        subst e2
        exact hR
      · rintro ⟨_, hR⟩; exact hR c d hV
    · rename_i hnone
      simp only [true_iff]
      refine ⟨hH, fun c d h' => ?_⟩
      have := HEval.deterministic hV h'
      subst this
      simp [binChildren] at hnone
  · cases h

theorem Hf_sound : ∀ n t v, Hf n t = some v → (v = true ↔ HasHead t) := by
  intro n
  induction n with
  | zero => intro t v h; cases h
  | succ n ih =>
    intro t v h
    cases t with
    | s =>
      cases h
      simp only [true_iff]
      exact ⟨_, .s⟩
    | app f z =>
      unfold Hf at h
      split at h
      · rename_i h1
        cases h
        have := ih f false h1
        simp only [Bool.false_eq_true, false_iff] at this ⊢
        exact fun h' => this (hasHead_of_app h')
      · rename_i V h1 h2
        have hfV := headF_sound h2
        split at h
        · rename_i hb
          cases h
          simp only [true_iff]
          exact binChildren_none hfV hb
        · rename_i a b hb
          rw [binChildren_some] at hb
          subst hb
          split at h
          · rename_i hc
            obtain ⟨rfl, hzt⟩ := hc
            rw [heval_SpS_iff] at hfV
            subst hfV
            split at h
            · rename_i hz
              subst hz
              rw [hasHead_SaS_S]
              exact ih _ v h
            · rename_i hz
              rw [hasHead_SaS_tower ((towerB_iff z).1 hzt) hz]
              exact contB_sound (fun w hw => ih _ w hw) (fun W hW => headF_sound hW) h
          · rename_i hc
            cases h
            rw [ReadyB_iff, hasHead_jump_wide hfV (by
              rintro ⟨h1, h2⟩; exact hc ⟨h1, (towerB_iff z).2 h2⟩)]
      · cases h

def sig : STerm → ℕ
  | .s => 0
  | .app p q => sig p + sig q + (if q = .s then leaves p else 0)

theorem Hf_complete_aux : ∀ L t, leaves t = L → ∃ N, ∀ n, N ≤ n → Hf n t ≠ none := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ihL =>
    intro t
    induction hS : sig t using Nat.strong_induction_on generalizing t with
    | _ S0 ihS =>
    intro hL
    subst hL hS
    cases t with
    | s => exact ⟨1, fun n hn => by obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; simp [Hf]⟩
    | app f z =>
      obtain ⟨N1, hN1⟩ := ihL (leaves f) (by simp [leaves]; have := leaves_pos z; omega) f rfl
      by_cases hf : HasHead f
      · obtain ⟨V, hV⟩ := hf
        obtain ⟨N2, hN2⟩ := headF_complete hV

        cases hbc : binChildren V with
        | none =>
          refine ⟨max N1 N2 + 1, fun n hn => ?_⟩
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hN1 k (by omega))
          have hw' : w = true := (Hf_sound k f w hw).2 ⟨V, hV⟩
          subst hw'
          simp [Hf, hw, hN2 k (by omega), hbc]
        | some ab =>
          obtain ⟨a, b⟩ := ab
          have hVab := binChildren_some.1 hbc
          subst hVab
          by_cases hc : b = .s ∧ towerB z = true
          · obtain ⟨rfl, hzt⟩ := hc
            have hfe := heval_SpS_iff.1 hV
            subst hfe
            by_cases hz : z = .s
            · subst hz
              obtain ⟨N3, hN3⟩ := ihS (sig (.app (.app a .s) (.app .s .s))) (by
                simp [sig, leaves]; split <;> omega) _ rfl (by simp [leaves]; omega)
              refine ⟨max (max N1 N2) N3 + 1, fun n hn => ?_⟩
              obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
              obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hN1 k (by omega))
              have hw' : w = true := (Hf_sound k _ w hw).2 ⟨_, hV⟩
              subst hw'
              have h3 := hN3 k (by omega)
              simp [Hf, hw, hN2 k (by omega), binChildren]
              exact h3
            · obtain ⟨N3, hN3⟩ := ihL (leaves (.app a z)) (by simp [leaves]; omega) _ rfl
              by_cases haz : HasHead (.app a z)
              · obtain ⟨W, hW⟩ := haz
                obtain ⟨N4, hN4⟩ := headF_complete hW
                refine ⟨max (max N1 N2) (max N3 N4) + 1, fun n hn => ?_⟩
                obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
                obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hN1 k (by omega))
                have hw' : w = true := (Hf_sound k _ w hw).2 ⟨_, hV⟩
                subst hw'
                obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (hN3 k (by omega))
                have hu' : u = true := (Hf_sound k _ u hu).2 ⟨_, hW⟩
                subst hu'
                simp [Hf, hw, hN2 k (by omega), binChildren, hzt, hz, contB, hu, hN4 k (by omega)]
              · refine ⟨max (max N1 N2) N3 + 1, fun n hn => ?_⟩
                obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
                obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hN1 k (by omega))
                have hw' : w = true := (Hf_sound k _ w hw).2 ⟨_, hV⟩
                subst hw'
                obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (hN3 k (by omega))
                have hu' : u = false := by
                  cases u
                  · rfl
                  · exact absurd ((Hf_sound k _ true hu).1 rfl) haz
                subst hu'
                simp [Hf, hw, hN2 k (by omega), binChildren, hzt, hz, contB, hu]
          · refine ⟨max N1 N2 + 1, fun n hn => ?_⟩
            obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
            obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hN1 k (by omega))
            have hw' : w = true := (Hf_sound k f w hw).2 ⟨_, hV⟩
            subst hw'
            simp [Hf, hw, hN2 k (by omega), binChildren, hc]
      · refine ⟨N1 + 1, fun n hn => ?_⟩
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hN1 k (by omega))
        have hw' : w = false := by
          cases w
          · rfl
          · exact absurd ((Hf_sound k f true hw).1 rfl) hf
        subst hw'
        simp [Hf, hw]

theorem Hf_complete (t : STerm) : ∃ N, ∀ n, N ≤ n → Hf n t ≠ none :=
  Hf_complete_aux _ t rfl

def encEquiv : STerm ≃ ℕ := ⟨enc, dec, dec_enc, enc_dec⟩

instance : Primcodable STerm := Primcodable.ofEquiv ℕ encEquiv

theorem enc_primrec : Primrec enc := (Primrec.of_equiv (e := encEquiv) : _)

theorem dec_primrec : Primrec dec := (Primrec.of_equiv_symm (e := encEquiv) : _)

def lft : STerm → STerm
  | .s => .s
  | .app a _ => a

def rgt : STerm → STerm
  | .s => .s
  | .app _ b => b

theorem lft_eq (t : STerm) : lft t = dec ((enc t - 1).unpair.1) := by
  cases t with
  | s => simp [lft, enc, dec]
  | app a b => simp [lft, enc, Nat.unpair_pair, dec_enc]

theorem rgt_eq (t : STerm) : rgt t = dec ((enc t - 1).unpair.2) := by
  cases t with
  | s => simp [rgt, enc, dec]
  | app a b => simp [rgt, enc, Nat.unpair_pair, dec_enc]

theorem lft_primrec : Primrec lft :=
  (dec_primrec.comp (Primrec.fst.comp (Primrec.unpair.comp
    (Primrec.nat_sub.comp enc_primrec (Primrec.const 1))))).of_eq fun t => (lft_eq t).symm

theorem rgt_primrec : Primrec rgt :=
  (dec_primrec.comp (Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.nat_sub.comp enc_primrec (Primrec.const 1))))).of_eq fun t => (rgt_eq t).symm

theorem app_primrec : Primrec₂ STerm.app :=
  (dec_primrec.comp (Primrec.succ.comp (Primrec₂.natPair.comp (enc_primrec.comp Primrec.fst)
    (enc_primrec.comp Primrec.snd)))).of_eq fun p => by
      show dec (Nat.pair (enc p.1) (enc p.2) + 1) = STerm.app p.1 p.2
      rw [← dec_enc (STerm.app p.1 p.2)]; rfl

def foldT {σ : Type} (c : σ) (g : STerm → STerm → σ → σ → σ) : STerm → σ
  | .s => c
  | .app a b => g a b (foldT c g a) (foldT c g b)

theorem foldT_primrec {σ : Type} [Primcodable σ] (c : σ) {g : STerm → STerm → σ → σ → σ}
    (hg : Primrec (fun p : (STerm × STerm) × (σ × σ) => g p.1.1 p.1.2 p.2.1 p.2.2)) :
    Primrec (foldT c g) := by
  let F : ℕ → σ := fun n => foldT c g (dec n)
  let G : List σ → σ := fun L =>
    if L.length = 0 then c else
      g (dec (L.length - 1).unpair.1) (dec (L.length - 1).unpair.2)
        (L.getD (L.length - 1).unpair.1 c) (L.getD (L.length - 1).unpair.2 c)
  have hG : Primrec G := by
    have hk : Primrec fun L : List σ => (L.length - 1).unpair :=
      Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
    refine Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 0)) (Primrec.const c) ?_
    exact hg.comp (Primrec.pair
      (Primrec.pair (dec_primrec.comp (Primrec.fst.comp hk)) (dec_primrec.comp (Primrec.snd.comp hk)))
      (Primrec.pair ((Primrec.list_getD c).comp Primrec.id (Primrec.fst.comp hk))
        ((Primrec.list_getD c).comp Primrec.id (Primrec.snd.comp hk))))
  have hF : Primrec F := by
    have := Primrec.nat_strong_rec (fun (_ : Unit) n => F n) (g := fun _ L => some (G L))
      (Primrec.option_some.comp (hG.comp Primrec.snd)).to₂ (fun _ n => by
        cases n with
        | zero => simp [G, F, dec, foldT]
        | succ k =>
          have h1 : k.unpair.1 < k + 1 := by have := Nat.unpair_left_le k; omega
          have h2 : k.unpair.2 < k + 1 := by have := Nat.unpair_right_le k; omega
          simp only [G, F, List.length_map, List.length_range, Nat.add_sub_cancel, Nat.succ_ne_zero,
            ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getD_eq_getElem _ _ (by simpa using h2)]
          simp [dec, foldT])
    exact this.comp (Primrec.const ()) Primrec.id
  exact (hF.comp enc_primrec).of_eq fun t => by simp [F, dec_enc]

theorem towerB_eq (t : STerm) : towerB t = foldT true (fun a _ _ rt => a == .s && rt) t := by
  induction t with
  | s => rfl
  | app a b _ ihb => simp [towerB, foldT, ihb]

theorem towerB_primrec : Primrec towerB :=
  (foldT_primrec true (Primrec.and.comp (Primrec.beq.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.const STerm.s)) (Primrec.snd.comp Primrec.snd))).of_eq fun t => (towerB_eq t).symm

theorem DB_eq (t : STerm) :
    DB t = foldT false (fun f z rf _ => f == .app .s .s || (z == .s && rf)) t := by
  induction t with
  | s => rfl
  | app f z ihf _ => simp [DB, foldT, ihf]

theorem DB_primrec : Primrec DB :=
  (foldT_primrec false (Primrec.or.comp (Primrec.beq.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.const (STerm.app .s .s))) (Primrec.and.comp (Primrec.beq.comp
      (Primrec.snd.comp Primrec.fst) (Primrec.const STerm.s)) (Primrec.fst.comp Primrec.snd)))).of_eq
    fun t => (DB_eq t).symm

def isSxy (f : STerm) : Bool := !(f == .s) && !(lft f == .s) && lft (lft f) == .s

theorem isSxy_primrec : Primrec isSxy :=
  Primrec.and.comp (Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp Primrec.id (Primrec.const _)))
    (Primrec.not.comp (Primrec.beq.comp lft_primrec (Primrec.const _))))
    (Primrec.beq.comp (lft_primrec.comp lft_primrec) (Primrec.const _))

theorem isSxy_iff (f : STerm) : isSxy f = true ↔ ∃ x y, f = .app (.app .s x) y := by
  constructor
  · intro h
    match f, h with
    | .app (.app .s x) y, _ => exact ⟨x, y, rfl⟩
    | .s, h => simp [isSxy] at h
    | .app .s _, h => simp [isSxy, lft] at h
    | .app (.app (.app _ _) _) _, h => simp [isSxy, lft] at h
  · rintro ⟨x, y, rfl⟩; simp [isSxy, lft]

def hstepG (f z : STerm) (rf : Option STerm) : Option STerm :=
  if isSxy f then some (.app (.app (rgt (lft f)) z) (.app (rgt f) z)) else rf.map (fun f' => .app f' z)

theorem hstep_eq (t : STerm) : hstep t = foldT none (fun f z rf _ => hstepG f z rf) t := by
  induction t with
  | s => rfl
  | app f z ihf _ =>
    show hstep (.app f z) = hstepG f z (foldT none (fun f z rf _ => hstepG f z rf) f)
    rw [← ihf]
    unfold hstepG
    rcases hstep_app_cases f with ⟨x, y, rfl⟩ | hc
    · simp [hstep_redex, isSxy, lft, rgt]
    · rw [hc]
      have : isSxy f = false := by
        cases h : isSxy f
        · rfl
        · obtain ⟨x, y, rfl⟩ := (isSxy_iff _).1 h
          have := hc z
          rw [hstep_redex, hstep_head (Or.inr (Or.inr ⟨x, y, rfl⟩))] at this
          cases this
      simp [this]

theorem hstep_primrec : Primrec hstep := by
  have hg : Primrec (fun p : (STerm × STerm) × (Option STerm × Option STerm) =>
      hstepG p.1.1 p.1.2 p.2.1) := by
    unfold hstepG
    refine Primrec.ite (Primrec.eq.comp (isSxy_primrec.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.const true)) ?_ ?_
    · exact Primrec.option_some.comp (app_primrec.comp
        (app_primrec.comp (rgt_primrec.comp (lft_primrec.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.fst))
        (app_primrec.comp (rgt_primrec.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)))
    · have hz : Primrec (fun q : ((STerm × STerm) × (Option STerm × Option STerm)) × STerm =>
          q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      exact Primrec.option_map (Primrec.fst.comp Primrec.snd) (app_primrec.comp Primrec.snd hz).to₂
  exact (foldT_primrec none hg).of_eq fun t => (hstep_eq t).symm

theorem hrun_primrec : Primrec₂ hrun := by
  have : Primrec fun p : ℕ × STerm => (fun u => (hstep u).getD u)^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd
      (Primrec.option_getD.comp (hstep_primrec.comp Primrec.snd) Primrec.snd).to₂
  exact this.to₂

theorem headF_primrec : Primrec₂ headF := by
  have h1 : Primrec fun p : ℕ × STerm => hrun p.1 p.2 := hrun_primrec
  have : Primrec fun p : ℕ × STerm =>
      if (hstep (hrun p.1 p.2)).isSome = false then some (hrun p.1 p.2) else none :=
    Primrec.ite (Primrec.eq.comp (Primrec.option_isSome.comp (hstep_primrec.comp h1)) (Primrec.const false))
      (Primrec.option_some.comp h1) (Primrec.const none)
  refine this.to₂.of_eq fun n t => ?_
  simp only [headF]
  cases hstep (hrun n t) <;> simp

@[simp] theorem app_beq_s (a b : STerm) : (STerm.app a b == STerm.s) = false := by
  simp [beq_eq_false_iff_ne]

@[simp] theorem s_beq_s : (STerm.s == STerm.s) = true := by simp

def readyR1' (p z : STerm) : Bool :=
  towerB (.app p z) || DB (.app p z) || (!(p == .s) && lft p == .s && z == .s && readyR2 (rgt p))

theorem readyR1_eq' (p z : STerm) : readyR1 p z = readyR1' p z := by
  match p, z with
  | .s, _ => simp [readyR1, readyR1']
  | .app .s q, .s => simp [readyR1, readyR1', lft, rgt]
  | .app .s q, .app _ _ => simp [readyR1, readyR1', lft]
  | .app (.app _ _) q, _ => simp [readyR1, readyR1', lft]

def ReadyB' (t : STerm) : Bool :=
  if t = .s then true
  else if towerB (rgt t) = true then
    towerB (lft t) || DB (lft t) ||
      (isSxy (lft t) && rgt (lft t) == .s && readyR1' (rgt (lft (lft t))) (rgt t))
  else towerB (lft t)

theorem ReadyB_eq' (t : STerm) : ReadyB t = ReadyB' t := by
  match t with
  | .s => simp [ReadyB, ReadyB']
  | .app f z =>
    by_cases hz : towerB z = true
    · simp only [ReadyB, ReadyB', lft, rgt, hz, reduceCtorEq, ↓reduceIte]
      congr 1
      match f with
      | .s => simp [isSxy]
      | .app .s _ => simp [isSxy, lft]
      | .app (.app .s p) .s => simp [isSxy, lft, readyR1_eq']
      | .app (.app .s p) (.app _ _) => simp [isSxy, lft]
      | .app (.app (.app _ _) _) _ => simp [isSxy, lft]
    · simp [ReadyB, ReadyB', lft, rgt, hz]

theorem readyR2_primrec : Primrec readyR2 := by
  have h : Primrec fun q : STerm => STerm.app q T2 := app_primrec.comp Primrec.id (Primrec.const _)
  exact Primrec.or.comp (towerB_primrec.comp h) (DB_primrec.comp h)

theorem readyR1'_primrec : Primrec₂ readyR1' := by
  have h : Primrec fun p : STerm × STerm => STerm.app p.1 p.2 := app_primrec
  have hb := fun (u : STerm × STerm → STerm) (hu : Primrec u) (c : STerm) =>
    (Primrec.beq.comp hu (Primrec.const c) : Primrec fun p => u p == c)
  exact (Primrec.or.comp (Primrec.or.comp (towerB_primrec.comp h) (DB_primrec.comp h))
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.not.comp (hb _ Primrec.fst _)) (hb _ (lft_primrec.comp Primrec.fst) _))
      (hb _ Primrec.snd _)) (readyR2_primrec.comp (rgt_primrec.comp Primrec.fst)))).to₂

theorem ReadyB_primrec : Primrec ReadyB := by
  refine (?_ : Primrec ReadyB').of_eq fun t => (ReadyB_eq' t).symm
  unfold ReadyB'
  refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const _)) (Primrec.const _) ?_
  refine Primrec.ite (Primrec.eq.comp (towerB_primrec.comp rgt_primrec) (Primrec.const _)) ?_
    (towerB_primrec.comp lft_primrec)
  exact Primrec.or.comp (Primrec.or.comp (towerB_primrec.comp lft_primrec) (DB_primrec.comp lft_primrec))
    (Primrec.and.comp (Primrec.and.comp (isSxy_primrec.comp lft_primrec)
      (Primrec.beq.comp (rgt_primrec.comp lft_primrec) (Primrec.const _)))
      (readyR1'_primrec.comp (rgt_primrec.comp (lft_primrec.comp lft_primrec)) rgt_primrec))

def contB' (z : STerm) (r : Option Bool) (hd : Option STerm) : Option Bool :=
  if r = some false then some false
  else if r = some true ∧ hd.isSome = true then
    some (if isSxy (hd.getD .s) = true then ReadyB (.app (rgt (lft (hd.getD .s))) (.app .s z)) else true)
  else none

theorem contB_eq' (z : STerm) (r : Option Bool) (hd : Option STerm) : contB z r hd = contB' z r hd := by
  rcases r with _ | _ | _ <;> rcases hd with _ | V <;> simp [contB, contB']
  match V with
  | .s => simp [binChildren, isSxy]
  | .app .s _ => simp [binChildren, isSxy, lft]
  | .app (.app .s a) b => simp [binChildren, isSxy, lft, rgt]
  | .app (.app (.app _ _) _) _ => simp [binChildren, isSxy, lft]

def aOf (n : ℕ) (t : STerm) : STerm := rgt (lft ((headF n (lft t)).getD .s))

def HfStep (n : ℕ) (t : STerm) (r0 r1 r2 : Option Bool) : Option Bool :=
  if t = .s then some true
  else if r0 = some false then some false
  else if r0 = some true ∧ (headF n (lft t)).isSome = true then
    (if isSxy ((headF n (lft t)).getD .s) = true then
      (if rgt ((headF n (lft t)).getD .s) = .s ∧ towerB (rgt t) = true then
         (if rgt t = .s then r1 else contB' (rgt t) r2 (headF n (.app (aOf n t) (rgt t))))
       else some (ReadyB (.app (aOf n t) (rgt t))))
     else some true)
  else none

theorem Hf_succ_eq (n : ℕ) (t : STerm) :
    Hf (n + 1) t = HfStep n t (Hf n (lft t)) (Hf n (.app (.app (aOf n t) .s) (.app .s .s)))
      (Hf n (.app (aOf n t) (rgt t))) := by
  cases t with
  | s => simp [Hf, HfStep]
  | app f z =>
    rw [Hf]
    unfold HfStep aOf
    simp only [lft, rgt]
    by_cases hA : Hf n f = some false
    · simp [hA]
    · by_cases hB : Hf n f = some true ∧ (headF n f).isSome = true
      · obtain ⟨hB1, hB2⟩ := hB
        obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 hB2
        simp only [hB1, hV]
        simp
        match V with
        | .s => simp [binChildren, isSxy]
        | .app .s _ => simp [binChildren, isSxy, lft]
        | .app (.app .s a) b => simp [binChildren, isSxy, lft, contB_eq']
        | .app (.app (.app _ _) _) _ => simp [binChildren, isSxy, lft]
      · have : Hf n f = none ∨ (Hf n f = some true ∧ headF n f = none) := by
          rcases h : Hf n f with _ | _ | _
          · exact Or.inl rfl
          · exact absurd h hA
          · rw [h] at hB
            cases h' : headF n f with
            | none => exact Or.inr ⟨rfl, rfl⟩
            | some V => rw [h'] at hB; simp at hB
        rcases this with h | ⟨h1, h2⟩
        · simp [h]
        · simp [h1, h2]

theorem contB'_primrec : Primrec (fun q : STerm × (Option Bool × Option STerm) => contB' q.1 q.2.1 q.2.2) := by
  unfold contB'
  have hr : Primrec (fun q : STerm × (Option Bool × Option STerm) => q.2.1) := Primrec.fst.comp Primrec.snd
  have hd : Primrec (fun q : STerm × (Option Bool × Option STerm) => q.2.2) := Primrec.snd.comp Primrec.snd
  have hV : Primrec (fun q : STerm × (Option Bool × Option STerm) => q.2.2.getD STerm.s) :=
    Primrec.option_getD.comp hd (Primrec.const _)
  refine Primrec.ite (Primrec.eq.comp hr (Primrec.const _)) (Primrec.const _) ?_
  refine Primrec.ite (PrimrecPred.and (Primrec.eq.comp hr (Primrec.const _))
    (Primrec.eq.comp (Primrec.option_isSome.comp hd) (Primrec.const _))) ?_ (Primrec.const _)
  refine Primrec.option_some.comp ?_
  refine Primrec.ite (Primrec.eq.comp (isSxy_primrec.comp hV) (Primrec.const _)) ?_ (Primrec.const _)
  exact ReadyB_primrec.comp (app_primrec.comp (rgt_primrec.comp (lft_primrec.comp hV))
    (app_primrec.comp (Primrec.const _) Primrec.fst))

theorem aOf_primrec : Primrec₂ aOf :=
  (rgt_primrec.comp (lft_primrec.comp (Primrec.option_getD.comp
    (headF_primrec.comp Primrec.fst (lft_primrec.comp Primrec.snd)) (Primrec.const STerm.s)))).to₂

theorem HfStep_primrec : Primrec (fun p : (ℕ × STerm) × (Option Bool × (Option Bool × Option Bool)) =>
    HfStep p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold HfStep
  have hn : Primrec (fun p : (ℕ × STerm) × (Option Bool × (Option Bool × Option Bool)) => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun p : (ℕ × STerm) × (Option Bool × (Option Bool × Option Bool)) => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have r0 : Primrec (fun p : (ℕ × STerm) × (Option Bool × (Option Bool × Option Bool)) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have r1 : Primrec (fun p : (ℕ × STerm) × (Option Bool × (Option Bool × Option Bool)) => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have r2 : Primrec (fun p : (ℕ × STerm) × (Option Bool × (Option Bool × Option Bool)) => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hd := headF_primrec.comp hn (lft_primrec.comp ht)
  have hV := Primrec.option_getD.comp hd (Primrec.const STerm.s)
  have ha := aOf_primrec.comp hn ht
  have hz := rgt_primrec.comp ht
  refine Primrec.ite (Primrec.eq.comp ht (Primrec.const _)) (Primrec.const _) ?_
  refine Primrec.ite (Primrec.eq.comp r0 (Primrec.const _)) (Primrec.const _) ?_
  refine Primrec.ite (PrimrecPred.and (Primrec.eq.comp r0 (Primrec.const _))
    (Primrec.eq.comp (Primrec.option_isSome.comp hd) (Primrec.const _))) ?_ (Primrec.const _)
  refine Primrec.ite (Primrec.eq.comp (isSxy_primrec.comp hV) (Primrec.const _)) ?_ (Primrec.const _)
  refine Primrec.ite (PrimrecPred.and (Primrec.eq.comp (rgt_primrec.comp hV) (Primrec.const _))
    (Primrec.eq.comp (towerB_primrec.comp hz) (Primrec.const _))) ?_
    (Primrec.option_some.comp (ReadyB_primrec.comp (app_primrec.comp ha hz)))
  refine Primrec.ite (Primrec.eq.comp hz (Primrec.const _)) r1 ?_
  exact contB'_primrec.comp (Primrec.pair hz (Primrec.pair r2
    (headF_primrec.comp hn (app_primrec.comp ha hz))))

theorem Hf_primrec : Primrec₂ Hf := by
  let l : ℕ × STerm → List (ℕ × STerm) := fun b =>
    if b.1 = 0 then [] else
      [(b.1 - 1, lft b.2), (b.1 - 1, .app (.app (aOf (b.1 - 1) b.2) .s) (.app .s .s)),
       (b.1 - 1, .app (aOf (b.1 - 1) b.2) (rgt b.2))]
  let g : ℕ × STerm → List (Option Bool) → Option (Option Bool) := fun b L =>
    if b.1 = 0 then some none else
      some (HfStep (b.1 - 1) b.2 (L.getD 0 none) (L.getD 1 none) (L.getD 2 none))
  have hl : Primrec l := by
    have hn : Primrec fun b : ℕ × STerm => b.1 - 1 := Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)
    have ha : Primrec fun b : ℕ × STerm => aOf (b.1 - 1) b.2 := aOf_primrec.comp hn Primrec.snd
    refine Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const []) ?_
    refine Primrec.list_cons.comp (Primrec.pair hn (lft_primrec.comp Primrec.snd)) ?_
    refine Primrec.list_cons.comp (Primrec.pair hn (app_primrec.comp (app_primrec.comp ha
      (Primrec.const _)) (Primrec.const _))) ?_
    exact Primrec.list_cons.comp (Primrec.pair hn (app_primrec.comp ha (rgt_primrec.comp Primrec.snd)))
      (Primrec.const [])
  have hg : Primrec₂ g := by
    have hn : Primrec fun p : (ℕ × STerm) × List (Option Bool) => p.1.1 - 1 :=
      Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1)
    have hL := fun i : ℕ => ((Primrec.list_getD (none : Option Bool)).comp Primrec.snd (Primrec.const i) :
      Primrec fun p : (ℕ × STerm) × List (Option Bool) => p.2.getD i none)
    refine (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0))
      (Primrec.const _) (Primrec.option_some.comp (HfStep_primrec.comp (Primrec.pair
        (Primrec.pair hn (Primrec.snd.comp Primrec.fst))
        (Primrec.pair (hL 0) (Primrec.pair (hL 1) (hL 2))))))).to₂
  have := Primrec.nat_omega_rec' (fun b : ℕ × STerm => Hf b.1 b.2) (m := fun b => b.1) Primrec.fst hl hg
    (fun b b' hb => by
      simp only [l] at hb
      split at hb
      · simp at hb
      · simp at hb; rcases hb with rfl | rfl | rfl <;> simp <;> omega)
    (fun b => by
      obtain ⟨n, t⟩ := b
      cases n with
      | zero => simp [g, l, Hf]
      | succ k => simp [g, l, Hf_succ_eq])
  exact this.to₂

theorem hasHead_computable : ComputablePred HasHead := by
  classical
  rw [ComputablePred.computable_iff_re_compl_re']
  have hre : ∀ v : Bool, REPred fun t : STerm => ∃ n, Hf n t = some v := by
    intro v
    have hc : Computable₂ fun (t : STerm) (n : ℕ) => decide (Hf n t = some v) :=
      (Primrec.eq.comp (Hf_primrec.comp Primrec.snd Primrec.fst) (Primrec.const (some v))).decide.to_comp.to₂
    have hr : Partrec fun t => (Nat.rfind fun n => (decide (Hf n t = some v) : Part Bool)).map (fun _ => ()) :=
      (Partrec.rfind hc.partrec₂).map (Computable.const ()).to₂
    refine hr.of_eq fun t => Part.ext' ?_ (fun _ _ => rfl)
    simp only [Part.map_Dom, Part.assert, Part.some_dom, exists_prop, and_true]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 h
      exact ⟨k, by simpa using Nat.rfind_spec hk⟩
    · rintro ⟨k, hk⟩
      obtain ⟨j, hj, _⟩ := Nat.rfind_min' (p := fun n => decide (Hf n t = some v)) (by simpa using hk)
      exact Part.dom_iff_mem.2 ⟨j, hj⟩
  have key : ∀ t (v : Bool), (∃ n, Hf n t = some v) ↔ (v = true ↔ HasHead t) := by
    intro t v
    constructor
    · rintro ⟨n, hn⟩; exact Hf_sound n t v hn
    · intro hv
      obtain ⟨N, hN⟩ := Hf_complete t
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hN N le_rfl)
      have := Hf_sound N t w hw
      have : w = v := by
        cases v <;> cases w <;> simp_all
      exact ⟨N, this ▸ hw⟩
  exact ⟨(hre true).of_eq fun t => by rw [key]; simp,
    (hre false).of_eq fun t => by rw [key]; simp⟩

theorem rayStep_det {t y y' : STerm} (h : RayStep y t) (h' : RayStep y' t) : y = y' := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨x', hx'⟩ := h'
  have := HEval.deterministic hx hx'
  injection this

def RayReach (t u : STerm) : Prop := Relation.ReflTransGen (fun a b => RayStep b a) t u

def IsZ (u : STerm) : Prop := ∃ m n, u = Z m n

def Exc (t : STerm) : Prop :=
  (∀ u, RayReach t u → ∃ y, RayStep y u) ∧ (∀ u, RayReach t u → ¬ IsZ u)

theorem exc_step {t y : STerm} (h : RayStep y t) : Exc t ↔ Exc y ∧ ¬ IsZ t := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun u hu => h1 u (Relation.ReflTransGen.head h hu),
      fun u hu => h2 u (Relation.ReflTransGen.head h hu)⟩, h2 t .refl⟩
  · rintro ⟨⟨h1, h2⟩, hz⟩
    have key : ∀ u, RayReach t u → u = t ∨ RayReach y u := by
      intro u hu
      induction hu using Relation.ReflTransGen.head_induction_on with
      | refl => exact Or.inl rfl
      | head r hr _ => cases rayStep_det r h; exact Or.inr hr
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · rcases key u hu with rfl | hu'
      · exact ⟨y, h⟩
      · exact h1 u hu'
    · rcases key u hu with rfl | hu'
      · exact hz
      · exact h2 u hu'

theorem not_exc_of_no_step {t : STerm} (h : ∀ y, ¬ RayStep y t) : ¬ Exc t := by
  rintro ⟨h1, _⟩
  obtain ⟨y, hy⟩ := h1 t .refl
  exact h y hy

theorem not_exc_of_no_head {t : STerm} (h : ¬ HasHead t) : ¬ Exc t :=
  not_exc_of_no_step fun _ ⟨_, hx⟩ => h ⟨_, hx⟩

theorem G_ne_Sa (m : ℕ) (a : STerm) : G m ≠ .app .s a := by
  cases m <;> simp [G, T2]

theorem Sab_not_Z (a b : STerm) : ¬ IsZ (.app (.app .s a) b) := by
  rintro ⟨m, n, h⟩
  injection h with e1 _
  exact G_ne_Sa m a e1.symm

theorem tower_not_exc (k : ℕ) : ¬ Exc (tower k) := by
  apply not_exc_of_no_step
  rintro y ⟨x, h⟩
  cases k with
  | zero => cases h
  | succ k =>
    have := HEval.deterministic h (heval_head (Or.inr (Or.inl ⟨tower k, rfl⟩)))
    cases this

theorem exc_wide {t : STerm} (h : Exc t) : ¬ IsTower t := by
  rintro ⟨k, rfl⟩; exact tower_not_exc k h

theorem qseq_wide {z b : STerm} (hz : ¬ IsTower z) : ∀ j, ¬ IsTower (qseq z (.app b z) j)
  | 0 => hz
  | 1 => fun h => hz (app_isTower h)
  | j + 2 => by
    intro h
    obtain ⟨k, hk⟩ := h
    cases k with
    | zero => cases hk
    | succ k =>
      injection hk with e1 _
      have := qseq_wide (b := b) hz j
      exact this ⟨0, e1⟩

theorem qseq_headless {z b : STerm} (hz : ¬ IsTower z) (j : ℕ) :
    ¬ HasHead (qseq z (.app b z) (j + 4)) := by
  rintro ⟨V, hV⟩
  have e : qseq z (.app b z) (j + 4) =
      .app (.app (qseq z (.app b z) j) (qseq z (.app b z) (j + 1))) (qseq z (.app b z) (j + 3)) := rfl
  rw [e] at hV
  exact three_wide_no_head hV _ _ _ rfl (qseq_wide hz j) (qseq_wide hz (j + 1)) (qseq_wide hz (j + 3))

theorem heval_SSy {g y : STerm} (h : HEval g (.app (.app .s .s) y)) :
    g = .app (.app .s .s) y ∨ ∃ y', y = .app y' .s := by
  cases h with
  | unary hf => rw [heval_to_Sx hf _ rfl]; exact Or.inl rfl
  | @jump f x' y'' w _ hf hv =>
    rcases D_app_imp hv _ _ y rfl rfl with hx | ⟨hy, _⟩
    · injection hx with e1 e2
      subst e1 e2
      have := HEval.deterministic hv (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩)))
      injection this with _ e
      exact Or.inr ⟨y'', e⟩
    · cases hy

theorem heval_ST2T2 {g : STerm} (h : HEval g (.app (.app .s T2) T2)) : g = .app (.app .s T2) T2 := by
  cases h with
  | unary hf => rw [heval_to_Sx hf _ rfl]
  | jump _ hv =>
    obtain ⟨x, p, he, _⟩ := jump_shape hv _ _ _ rfl
    injection he with e1 e2
    injection e1 with _ e3
    subst e3
    injection e2 with _ e4
    cases e4

theorem G_ne_s (m : ℕ) : G m ≠ .s := by
  cases m <;> simp [G]

theorem G_ne_appS (m : ℕ) (y : STerm) : G m ≠ .app y .s := by
  intro h
  cases m with
  | zero => simp [G, T2] at h
  | succ m => injection h with _ e; exact G_ne_s m e

theorem tower_jump {g y z : STerm} (k : ℕ) (h : HEval g (.app (.app .s (tower (k + 1))) y)) :
    HEval (.app g z) (.app (.app .s (qseq (.app y z) (.app z (.app y z)) k))
      (qseq (.app y z) (.app z (.app y z)) (k + 1))) :=
  (jump_iff h).2 (heval_tower k z (.app y z))

theorem S_jump {g y z : STerm} (h : HEval g (.app (.app .s .s) y)) :
    HEval (.app g z) (.app (.app .s z) (.app y z)) :=
  (jump_iff h).2 (.unary (.nullary .s))

theorem rayStep_of {t v w : STerm} (h : HEval t (.app (.app .s v) w)) : RayStep w t := ⟨v, h⟩

theorem qseq_headless3 {z b : STerm} (hz : ¬ IsTower z) (hb : ¬ IsTower b) (j : ℕ) :
    ¬ HasHead (qseq z (.app b z) (j + 3)) := by
  cases j with
  | zero =>
    rintro ⟨V, hV⟩
    exact three_wide_no_head hV _ _ _ rfl hb hz (qseq_wide (b := b) hz 2)
  | succ j => exact qseq_headless hz j

def RouteP (g : STerm) : Prop := ∀ z, ¬ IsTower z → Exc (.app g z) → Exc z
def RouteS (g b : STerm) : Prop := ∀ z, ¬ IsTower z → Exc (.app g z) → Exc (.app z (.app b z))
def RouteD (g : STerm) : Prop :=
  ∀ z, ¬ IsTower z → Exc (.app g z) → Exc (.app z (.app z (.app T2 z)))

def Route (g : STerm) : Prop :=
  RouteP g ∨ (∃ b, (b = .s ∨ Relation.TransGen RStep b g) ∧ (b = T2 → ∃ m, g = G m) ∧ RouteS g b) ∨
    RouteD g

theorem routeP_vacuous {g : STerm} (h : ∀ z, ¬ IsTower z → ¬ Exc (.app g z)) : Route g :=
  Or.inl fun z hz he => (h z hz he).elim

theorem wide_app {a z : STerm} (hz : ¬ IsTower z) : ¬ IsTower (.app a z) :=
  fun h => hz (app_isTower h)

theorem wide_app_left {a z : STerm} (ha : a ≠ .s) : ¬ IsTower (.app a z) := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => cases hk
  | succ k => injection hk with e _; exact ha e

theorem route (g : STerm) : Route g := by
  induction g using rstep_wf.induction with
  | _ g ih =>
  by_cases hH : HasHead g
  swap
  · exact routeP_vacuous fun z _ he => not_exc_of_no_head (fun h => hH (hasHead_of_app h)) he
  obtain ⟨V, hV⟩ := hH
  rcases hV.isHead with rfl | ⟨a, rfl⟩ | ⟨x, y, rfl⟩
  ·
    cases heval_to_s hV
    refine routeP_vacuous fun z _ => not_exc_of_no_step fun w ⟨v, h⟩ => ?_
    have := HEval.deterministic h (heval_head (Or.inr (Or.inl ⟨z, rfl⟩)))
    cases this
  ·
    cases heval_to_Sx hV _ rfl
    refine Or.inl fun z _ he => ?_
    exact ((exc_step (rayStep_of (heval_head (Or.inr (Or.inr ⟨a, z, rfl⟩))))).1 he).1
  · by_cases hx : IsTower x
    swap
    · refine routeP_vacuous fun z hz he => not_exc_of_no_head (fun ⟨W, hW⟩ => ?_) he
      exact three_wide_no_head ((jump_iff hV).1 hW) _ _ _ rfl hx hz (wide_app hz)
    obtain ⟨k, rfl⟩ := hx
    have hstepy : RStep y g := ⟨_, hV, k, rfl⟩
    cases k with
    | zero =>

      have hpass : ∀ z, Exc (.app g z) → Exc (.app y z) := fun z he =>
        ((exc_step (rayStep_of (S_jump (z := z) hV))).1 he).1
      rcases ih y hstepy with hP | ⟨b, hb, hT, hS⟩ | hD
      · exact Or.inl fun z hz he => hP z hz (hpass z he)
      · refine Or.inr (Or.inl ⟨b, ?_, ?_, fun z hz he => hS z hz (hpass z he)⟩)
        · rcases hb with rfl | hb
          · exact Or.inl rfl
          · exact Or.inr (hb.tail hstepy)
        · intro hbT
          obtain ⟨m, rfl⟩ := hT hbT
          rcases heval_SSy hV with rfl | ⟨y', hy'⟩
          · exact ⟨m + 1, rfl⟩
          · exact (G_ne_appS m y' hy').elim
      · exact Or.inr (Or.inr fun z hz he => hD z hz (hpass z he))
    | succ k =>
      cases k with
      | zero =>

        refine Or.inr (Or.inl ⟨y, Or.inr (.single hstepy), ?_, fun z hz he => ?_⟩)
        · rintro rfl
          exact ⟨0, heval_ST2T2 hV⟩
        · exact ((exc_step (rayStep_of (tower_jump (z := z) 0 hV))).1 he).1
      | succ k =>
        cases k with
        | zero =>

          have hpass : ∀ z, Exc (.app g z) → Exc (.app (.app y z) (.app z (.app y z))) := fun z he =>
            ((exc_step (rayStep_of (tower_jump (z := z) 1 hV))).1 he).1
          by_cases hy : IsTower y
          swap
          · refine routeP_vacuous fun z hz he => not_exc_of_no_head (fun ⟨W, hW⟩ => ?_) (hpass z he)
            exact three_wide_no_head hW _ _ _ rfl hy hz (wide_app_left (fun h => hz ⟨0, h⟩))
          obtain ⟨j, rfl⟩ := hy
          cases j with
          | zero =>
            refine Or.inr (Or.inl ⟨.s, Or.inl rfl, fun h => by simp [T2] at h, fun z hz he => ?_⟩)
            exact ((exc_step (rayStep_of (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))))).1
              (hpass z he)).1
          | succ j =>
            cases j with
            | zero =>
              refine Or.inr (Or.inr fun z hz he => ?_)
              exact ((exc_step (rayStep_of (heval_tower 0 z (.app z (.app T2 z))))).1 (hpass z he)).1
            | succ j =>
              refine routeP_vacuous fun z hz he => ?_
              have he2 := ((exc_step (rayStep_of (heval_tower (j + 1) z
                (.app z (.app (tower (j + 2)) z))))).1 (hpass z he)).1
              have hzs : z ≠ .s := fun h => hz ⟨0, h⟩
              cases j with
              | zero =>
                refine not_exc_of_no_head (fun ⟨W, hW⟩ => ?_) he2
                exact three_wide_no_head hW _ _ _ rfl hz (wide_app_left (by intro h; cases h))
                  (wide_app_left hzs)
              | succ j =>
                exact not_exc_of_no_head (qseq_headless3 (z := .app z (.app (tower (j + 3)) z)) (b := z)
                  (wide_app_left hzs) hz j) he2
        | succ k =>

          refine routeP_vacuous fun z hz he => ?_
          have he2 := ((exc_step (rayStep_of (tower_jump (z := z) (k + 2) hV))).1 he).1
          have hzs : z ≠ .s := fun h => hz ⟨0, h⟩
          exact not_exc_of_no_head (qseq_headless3 (z := .app y z) (b := z) (wide_app hz) hz k) he2

theorem exc_Sab {a w : STerm} (h : Exc (.app (.app .s a) w)) : Exc w :=
  ((exc_step (rayStep_of (heval_head (Or.inr (Or.inr ⟨a, w, rfl⟩))))).1 h).1

theorem exc_Sab' {z w : STerm} (h : Exc (.app (.app (.app .s .s) z) w)) : Exc (.app z w) :=
  ((exc_step (rayStep_of (heval_tower 0 z w))).1 h).1

theorem Sz_not_exc (z : STerm) : ¬ Exc (.app .s z) := by
  apply not_exc_of_no_step
  rintro y ⟨x, h⟩
  have := HEval.deterministic h (heval_head (Or.inr (Or.inl ⟨z, rfl⟩)))
  cases this

theorem exc_not_Z {t : STerm} (h : Exc t) : ¬ IsZ t := h.2 t .refl

theorem T2_eq : T2 = tower 1 := rfl

theorem unary_excl (g : STerm) : ∀ z, ¬ IsTower z → ¬ Exc (.app g (.app .s z)) := by
  induction g using rstep_wf.transGen.induction with
  | _ g ih =>
  intro z hz he
  have hSz : ¬ IsTower (.app .s z) := wide_app hz
  rcases route g with hP | ⟨b, hb, _, hS⟩ | hD
  · exact Sz_not_exc z (hP _ hSz he)
  · have h2 := exc_Sab (hS _ hSz he)
    rcases hb with rfl | hb
    · exact Sz_not_exc _ h2
    · exact ih b hb z hz h2
  · have h1 := exc_Sab (hD _ hSz he)
    have h2 := exc_Sab h1
    exact Sz_not_exc z (exc_Sab h2)

def Inert (u : STerm) : Prop := ∀ v, ¬ IsTower v → ¬ Exc (.app u v)

theorem inert_prod {a b : STerm} (ha : ¬ IsTower a) (hb : ¬ IsTower b) : Inert (.app a b) :=
  fun _ hv he => not_exc_of_no_head (fun ⟨_, hW⟩ => three_wide_no_head hW _ _ _ rfl ha hb hv) he

theorem ne_s_of_wide {u : STerm} (h : ¬ IsTower u) : u ≠ .s := fun e => h ⟨0, e⟩

theorem route_inert {g u : STerm} (hu : ¬ IsTower u) (hi : Inert u) (he : Exc (.app g u)) : Exc u := by
  rcases route g with hP | ⟨b, _, _, hS⟩ | hD
  · exact hP u hu he
  · exact (hi _ (wide_app hu) (hS u hu he)).elim
  · exact (hi _ (wide_app_left (ne_s_of_wide hu)) (hD u hu he)).elim

theorem typeSD_inert_arg {t u : STerm} (ht : (∃ b, RouteS t b) ∨ RouteD t) (hu : ¬ IsTower u)
    (hi : Inert u) : ¬ Exc (.app t u) := by
  intro he
  rcases ht with ⟨b, hS⟩ | hD
  · exact hi _ (wide_app hu) (hS u hu he)
  · exact hi _ (wide_app_left (ne_s_of_wide hu)) (hD u hu he)

def Excl (t : STerm) : Prop :=
  (∀ p, ¬ Exc (.app t (.app p t))) ∧ ¬ Exc (.app t (.app t (.app T2 t)))

theorem excl_route {g t : STerm} (hx : Excl t) (ht : ¬ IsTower t) (he : Exc (.app g t)) : Exc t := by
  rcases route g with hP | ⟨b, _, _, hS⟩ | hD
  · exact hP t ht he
  · exact (hx.1 b (hS t ht he)).elim
  · exact (hx.2 (hD t ht he)).elim

theorem excl_of_inert {t : STerm} (ht : ¬ IsTower t) (hi : Inert t) : Excl t :=
  ⟨fun _ => hi _ (wide_app ht), hi _ (wide_app_left (ne_s_of_wide ht))⟩

theorem excl_of_typeS {t b : STerm} (ht : ¬ IsTower t) (hb : ¬ IsTower b) (hS : RouteS t b) :
    Excl t := by
  refine ⟨fun p he => ?_, fun he => ?_⟩
  · have h1 := hS _ (wide_app ht) he

    have hv : ¬ IsTower (.app b (.app p t)) := wide_app (wide_app ht)
    have hvi : Inert (.app b (.app p t)) := inert_prod hb (wide_app ht)
    by_cases hp : IsTower p
    swap
    · exact not_exc_of_no_head (fun ⟨W, hW⟩ => three_wide_no_head hW _ _ _ rfl hp ht hv) h1
    obtain ⟨j, rfl⟩ := hp
    cases j with
    | zero => exact unary_excl b t ht (exc_Sab h1)
    | succ j =>
      cases j with
      | zero =>
        have h2 := ((exc_step (rayStep_of (heval_tower 0 t (.app b (.app (tower 1) t))))).1 h1).1
        exact typeSD_inert_arg (Or.inl ⟨b, hS⟩) hv hvi h2
      | succ j =>
        cases j with
        | zero =>
          have h2 := ((exc_step (rayStep_of (heval_tower 1 t (.app b (.app (tower 2) t))))).1 h1).1
          exact hvi _ (wide_app hv) h2
        | succ j =>
          have h2 := ((exc_step (rayStep_of (heval_tower (j + 2) t
            (.app b (.app (tower (j + 3)) t))))).1 h1).1
          exact not_exc_of_no_head (qseq_headless3 hv ht j) h2
  · have h1 := hS _ (wide_app_left (ne_s_of_wide ht)) he
    exact inert_prod ht (wide_app_left (by simp [T2])) _ (wide_app (wide_app_left (ne_s_of_wide ht))) h1

theorem T3_routeS (z : STerm) : RouteS (.app (.app .s T2) z) z := by
  intro w _ he
  exact ((exc_step (rayStep_of (heval_tower 1 z w))).1 he).1

theorem tall_excl {z : STerm} (hz : ¬ IsTower z) (j : ℕ) : Excl (.app (tower (j + 2)) z) := by
  cases j with
  | zero =>
    exact excl_of_typeS (wide_app_left (by simp [tower])) hz (T3_routeS z)
  | succ j =>
    refine excl_of_inert (wide_app_left (by simp [tower])) fun v hv he => ?_
    have h2 := ((exc_step (rayStep_of (heval_tower (j + 2) z v))).1 he).1
    exact not_exc_of_no_head (qseq_headless3 hv hz j) h2

theorem diagonal {z : STerm} (hz : ¬ IsTower z) (he : Exc (.app z (.app T2 z))) : Exc z := by
  have hu : ¬ IsTower (.app T2 z) := wide_app hz
  rcases route z with hP | ⟨b, _, hT, hS⟩ | hD
  · exact exc_Sab (hP _ hu he)
  · have h1 := exc_Sab' (hS _ hu he)
    by_cases hb : IsTower b
    swap
    · exact (typeSD_inert_arg (Or.inl ⟨b, hS⟩) (wide_app hu) (inert_prod hb hu) h1).elim
    obtain ⟨j, rfl⟩ := hb
    cases j with
    | zero => exact (unary_excl z _ hu h1).elim
    | succ j =>
      cases j with
      | zero =>
        obtain ⟨m, rfl⟩ := hT rfl
        exact (exc_not_Z he ⟨m, m + 1, rfl⟩).elim
      | succ j =>
        have h2 := hS _ (wide_app hu) h1
        exact ((tall_excl hu j).1 _ h2).elim
  · have h1 := exc_Sab' (hD _ hu he)
    exact (typeSD_inert_arg (Or.inr hD) (wide_app_left (by simp [T2]))
      (inert_prod hu (wide_app hu)) h1).elim

theorem wide_claim (g : STerm) : ∀ z, ¬ IsTower z → Exc (.app g z) → Exc z := by
  induction g using rstep_wf.transGen.induction with
  | _ g ih =>
  intro z hz he
  rcases route g with hP | ⟨b, hb, _, hS⟩ | hD
  · exact hP z hz he
  · have h1 := hS z hz he
    by_cases hbt : IsTower b
    swap
    · have h2 := route_inert (wide_app hz) (inert_prod hbt hz) h1
      rcases hb with rfl | hb
      · exact (hbt ⟨0, rfl⟩).elim
      · exact ih b hb z hz h2
    obtain ⟨j, rfl⟩ := hbt
    cases j with
    | zero => exact (unary_excl z z hz h1).elim
    | succ j =>
      cases j with
      | zero => exact diagonal hz h1
      | succ j =>
        have h2 := excl_route (tall_excl hz j) (wide_app hz) h1
        exact exc_Sab h2
  · have h1 := hD z hz he
    have hw : ¬ IsTower (.app z (.app T2 z)) := wide_app_left (ne_s_of_wide hz)
    exact diagonal hz (route_inert hw (inert_prod hz (wide_app hz)) h1)

theorem exc_iff_next {t : STerm} : Exc t ↔ ∃ y, RayStep y t ∧ Exc y := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h.1 t .refl
    exact ⟨y, hy, ((exc_step hy).1 h).1⟩
  · rintro ⟨y, hy, he⟩
    refine (exc_step hy).2 ⟨he, ?_⟩
    rintro ⟨m, n, rfl⟩
    obtain ⟨m', n', hs⟩ := Z_rayStep m n
    cases rayStep_det hy hs
    exact exc_not_Z he ⟨m', n', rfl⟩

theorem exc_jump {g x y z : STerm} (hg : HEval g (.app (.app .s x) y)) :
    Exc (.app g z) ↔ Exc (.app (.app x z) (.app y z)) := by
  rw [exc_iff_next, exc_iff_next]
  constructor
  · rintro ⟨w, ⟨v, hv⟩, he⟩; exact ⟨w, ⟨v, (jump_iff hg).1 hv⟩, he⟩
  · rintro ⟨w, ⟨v, hv⟩, he⟩; exact ⟨w, ⟨v, (jump_iff hg).2 hv⟩, he⟩

theorem RSuf_s {w : STerm} (h : RSuf w .s) : w = .s := by
  cases h; rfl

theorem tall_head_no_exc {f b u : STerm} (k : ℕ) (hf : HEval f (.app (.app .s (tower (k + 3))) b))
    (hu : ¬ IsTower u) : ¬ Exc (.app f u) := by
  intro he
  have h2 := ((exc_step (rayStep_of (tower_jump (z := u) (k + 2) hf))).1 he).1
  exact not_exc_of_no_head (qseq_headless3 (z := .app b u) (b := u) (wide_app hu) hu k) h2

theorem T3_head_exc {f b u : STerm} (hf : HEval f (.app (.app .s (tower 2)) b)) (hu : ¬ IsTower u)
    (he : Exc (.app f u)) : b = .s ∨ b = T2 := by
  have h1 := ((exc_step (rayStep_of (tower_jump (z := u) 1 hf))).1 he).1
  by_cases hb : IsTower b
  swap
  · exact (not_exc_of_no_head (fun ⟨W, hW⟩ => three_wide_no_head hW _ _ _ rfl hb hu
      (wide_app_left (ne_s_of_wide hu))) h1).elim
  obtain ⟨j, rfl⟩ := hb
  cases j with
  | zero => exact Or.inl rfl
  | succ j =>
    cases j with
    | zero => exact Or.inr rfl
    | succ j =>
      have hw : ¬ IsTower (.app u (.app (tower (j + 2)) u)) := wide_app_left (ne_s_of_wide hu)
      have h2 := ((exc_step (rayStep_of (heval_tower (j + 1) u (.app u (.app (tower (j + 2)) u))))).1
        h1).1
      cases j with
      | zero =>
        exact (not_exc_of_no_head (fun ⟨W, hW⟩ => three_wide_no_head hW _ _ _ rfl
          (ne_s_of_wide hu |> fun h => wide_app_left (a := u) (z := .app (tower 2) u) h |> fun _ => hu)
          (wide_app_left (by simp [tower])) (wide_app_left (ne_s_of_wide hu))) h2).elim
      | succ j => exact (not_exc_of_no_head (qseq_headless3 hw hu j) h2).elim

theorem forced_head {x z u : STerm} (hx : ¬ IsTower x) (hz : z ≠ .s) (hu : ¬ IsTower u)
    (he : Exc (.app (.app x z) u)) : ∃ b, HEval (.app x z) (.app (.app .s T2) b) := by
  obtain ⟨y, ⟨v, hv⟩⟩ := he.1 _ .refl
  have hR : Ready (.app x z) := (has_head_iff_ready hu).1 ⟨_, hv⟩
  rcases hR with h | ⟨a, h⟩ | ⟨k, b, hk⟩
  · cases h
  · injection h with e _; exact (hx ⟨0, e⟩).elim
  · cases hk with
    | unary hf => exact (hx ⟨k + 1, by rw [heval_to_Sx hf _ rfl]; rfl⟩).elim
    | jump hf hj =>
      obtain ⟨x', p, he', hs⟩ := jump_shape hj _ _ _ rfl
      injection he' with e1 e2
      injection e1 with _ e3
      subst e3
      have hk' := (jump_iff hf).2 hj
      cases k with
      | zero => exact (hz (RSuf_s hs)).elim
      | succ k =>
        cases k with
        | zero => exact ⟨_, hk'⟩
        | succ k =>
          cases k with
          | zero =>
            rcases T3_head_exc hk' hu he with h | h
            · cases e2.symm.trans h
            · have := e2.symm.trans h; simp [T2, tower] at this
          | succ k => exact (tall_head_no_exc k hk' hu he).elim

theorem exc_of_rayStep {t y : STerm} (h : RayStep y t) (he : Exc t) : Exc y := ((exc_step h).1 he).1

theorem excl_of_exc {x z : STerm} (hx : ¬ IsTower x) (hz : z ≠ .s) (he : Exc (.app x z)) :
    Excl (.app x z) := by
  have hw : ¬ IsTower (.app x z) := exc_wide he
  by_cases hi : Inert (.app x z)
  · exact excl_of_inert hw hi
  · simp only [Inert, not_forall, not_not] at hi
    obtain ⟨u, hu, hu'⟩ := hi
    obtain ⟨b, hb⟩ := forced_head hx hz hu hu'
    have hbx : Exc b := exc_of_rayStep (rayStep_of hb) he
    refine excl_of_typeS hw (exc_wide hbx) fun w _ hw' => ?_
    exact exc_of_rayStep (rayStep_of (tower_jump (z := w) 0 hb)) hw'

theorem tall_step {g x y z : STerm} (hg : HEval g (.app (.app .s x) y)) (hz : IsTower z) (hzs : z ≠ .s)
    (hy : y ≠ .s) (he : Exc (.app g z)) : RStep y g ∧ Exc (.app y z) := by
  have h1 := (exc_jump hg).1 he
  have hyz : ¬ IsTower (.app y z) := wide_app_left hy
  have h2 := wide_claim _ _ hyz h1
  have hyw : ¬ IsTower y := by
    rintro ⟨j, rfl⟩
    cases j with
    | zero => exact hy rfl
    | succ j =>
      obtain ⟨k, rfl⟩ := hz
      exact tower_not_exc k (exc_Sab h2)
  have hxt : IsTower x := by
    by_contra hx
    obtain ⟨b, hb⟩ := forced_head hx hzs hyz h1
    have h3 := exc_of_rayStep (rayStep_of (tower_jump (z := .app y z) 0 hb)) h1
    exact (excl_of_exc hyw hzs h2).1 b h3
  exact ⟨⟨x, hg, hxt⟩, h2⟩

theorem RSuf_rstep {g y w : STerm} (hs : RStep y g) (hw : RSuf w g) (hwt : IsTower w) : RSuf w y := by
  obtain ⟨x, hx, _⟩ := hs
  have hgw : ¬ IsTower g := fun ⟨k, hk⟩ => by
    subst hk
    cases k with
    | zero => cases hx
    | succ k =>
      have := HEval.deterministic hx (heval_head (Or.inr (Or.inl ⟨tower k, rfl⟩)))
      cases this
  cases hx with
  | unary hf =>
    cases heval_to_Sx hf _ rfl
    cases hw with
    | refl => exact (hgw hwt).elim
    | app h => exact h
  | jump _ hv =>
    obtain ⟨x', p, he, hs'⟩ := jump_shape hv _ _ _ rfl
    injection he with _ e2
    subst e2
    cases hw with
    | refl => exact (hgw hwt).elim
    | app h =>
      have key : ∀ {w a c : STerm}, RSuf w a → RSuf a c → RSuf w c := by
        intro w a c h1 h2
        induction h2 with
        | refl => exact h1
        | app _ ih => exact .app ih
      exact .app (key h hs')

theorem tall_arg_low (g : STerm) : ∀ z w, IsTower z → z ≠ .s → IsTower w → w ≠ .s → RSuf w g →
    ¬ Exc (.app g z) := by
  induction g using rstep_wf.induction with
  | _ g ih =>
  intro z w hz hzs hw hws hrs he
  obtain ⟨y, ⟨V, hV⟩⟩ := he.1 _ .refl
  obtain ⟨W, hW⟩ := hasHead_of_app ⟨_, hV⟩
  rcases hW.isHead with rfl | ⟨a, rfl⟩ | ⟨x, y', rfl⟩
  · cases heval_to_s hW
    have := HEval.deterministic hV (heval_head (Or.inr (Or.inl ⟨z, rfl⟩)))
    cases this
  · cases heval_to_Sx hW _ rfl
    obtain ⟨k, rfl⟩ := hz
    exact tower_not_exc k (exc_Sab he)
  · by_cases hy : y' = .s
    · subst hy
      cases heval_SpS_iff.1 hW
      cases hrs with
      | refl => exact wide_app_left (by simp) hw
      | app h => exact hws (RSuf_s h)
    · obtain ⟨hst, h2⟩ := tall_step hW hz hzs hy he
      exact ih y' hst z w hz hzs hw hws (RSuf_rstep hst hrs hw) h2

theorem tall_arg (g : STerm) : ∀ z, IsTower z → z ≠ .s → ¬ Exc (.app g z) := by
  induction g using rstep_wf.induction with
  | _ g ih =>
  intro z hz hzs he
  obtain ⟨y, ⟨V, hV⟩⟩ := he.1 _ .refl
  obtain ⟨W, hW⟩ := hasHead_of_app ⟨_, hV⟩
  rcases hW.isHead with rfl | ⟨a, rfl⟩ | ⟨x, y', rfl⟩
  · cases heval_to_s hW
    have := HEval.deterministic hV (heval_head (Or.inr (Or.inl ⟨z, rfl⟩)))
    cases this
  · cases heval_to_Sx hW _ rfl
    obtain ⟨k, rfl⟩ := hz
    exact tower_not_exc k (exc_Sab he)
  · by_cases hy : y' = .s
    · subst hy
      cases heval_SpS_iff.1 hW
      have h1 := (exc_jump (z := z) (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩)))).1 he
      have hSz : IsTower (.app .s z) := by obtain ⟨k, rfl⟩ := hz; exact ⟨k + 1, rfl⟩
      exact tall_arg_low _ _ z hSz (by simp) hz hzs (.app .refl) h1
    · obtain ⟨hst, h2⟩ := tall_step hW hz hzs hy he
      exact ih y' hst z hz hzs h2

theorem GS_inert (j : ℕ) : Inert (.app (G j) .s) := by
  induction j with
  | zero =>
    intro v hv he

    have hh : HEval (.app (G 0) .s) (.app (.app .s (.app T2 .s)) (.app .s (.app T2 .s))) :=
      .jump (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩)))
        (.jump (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))) (.unary (.nullary .s)))
    have h1 := (exc_jump hh).1 he
    exact not_exc_of_no_head (fun ⟨W, hW⟩ => three_wide_no_head hW _ _ _ rfl
      (wide_app_left (by simp [T2])) hv (wide_app hv)) h1
  | succ j ih =>
    intro v hv he
    have hh : HEval (.app (G (j + 1)) .s) (.app (.app .s .s) (.app (G j) .s)) :=
      .jump (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))) (.unary (.nullary .s))
    exact ih v hv (exc_Sab ((exc_jump hh).1 he))

theorem Z_head (m n : ℕ) : ∃ j p q, HEval (Z m n) (.app (.app .s (G j)) (Z p q)) := by
  cases m with
  | zero => exact ⟨_, _, _, heval_Z_zero n⟩
  | succ m => exact ⟨_, _, _, heval_Z_succ m n⟩

theorem S_arg_aux (u : STerm) (hu : (¬ ∃ y, RayStep y u) ∨ IsZ u) :
    ∀ g, RayReach g u → ¬ Exc (.app g .s) := by
  intro g hg
  induction hg using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro he
    obtain ⟨y, ⟨V, hV⟩⟩ := he.1 _ .refl
    obtain ⟨W, hW⟩ := hasHead_of_app ⟨_, hV⟩
    rcases hu with hu | ⟨m, n, rfl⟩
    · rcases hW.isHead with rfl | ⟨a, rfl⟩ | ⟨x, y', rfl⟩
      · cases heval_to_s hW
        have := HEval.deterministic hV (heval_head (Or.inr (Or.inl ⟨_, rfl⟩)))
        cases this
      · cases heval_to_Sx hW _ rfl
        exact tower_not_exc 0 (exc_Sab he)
      · exact hu ⟨y', x, hW⟩
    · obtain ⟨j, p, q, hZ⟩ := Z_head m n
      have h1 := (exc_jump hZ).1 he
      exact GS_inert j _ (wide_app_left (by cases p <;> simp [Z])) h1
  | @head g g' hs _ ih =>
    intro he
    obtain ⟨x, hx⟩ := hs
    have h1 := (exc_jump hx).1 he
    by_cases hg' : g' = .s
    · subst hg'
      cases heval_SpS_iff.1 hx
      exact tall_arg _ (.app .s .s) ⟨1, rfl⟩ (by simp) h1
    · exact ih (wide_claim _ _ (wide_app_left hg') h1)

theorem no_exc : ∀ t, ¬ Exc t := by
  intro t
  induction t with
  | s => exact tower_not_exc 0
  | app g z ihg ihz =>
    by_cases hz : IsTower z
    · obtain ⟨k, rfl⟩ := hz
      cases k with
      | zero =>
        have : ∃ u, RayReach g u ∧ ((¬ ∃ y, RayStep y u) ∨ IsZ u) := by
          by_contra hc
          push Not at hc
          exact ihg ⟨fun u hu => (hc u hu).1, fun u hu => (hc u hu).2⟩
        obtain ⟨u, hu, hu'⟩ := this
        exact S_arg_aux u hu' g hu
      | succ k => exact tall_arg g _ ⟨k + 1, rfl⟩ (by simp [tower])
    · exact fun he => ihz (wide_claim g z hz he)

theorem ray_classification (t : STerm) (hinf : ∀ u, RayReach t u → ∃ y, RayStep y u) :
    ∃ u, RayReach t u ∧ IsZ u := by
  by_contra h
  push Not at h
  exact no_exc t ⟨hinf, fun u hu hz => h u hu hz⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem

def BTn : ℕ → STerm → STerm → Prop
  | 0, _, _ => True
  | n + 1, a, b =>
    (¬ HasHead a ∧ ¬ HasHead b) ∨ (HEval a .s ∧ HEval b .s) ∨
    (∃ x x', HEval a (.app .s x) ∧ HEval b (.app .s x') ∧ BTn n x x') ∨
    (∃ x y x' y', HEval a (.app (.app .s x) y) ∧ HEval b (.app (.app .s x') y') ∧
      BTn n x x' ∧ BTn n y y')

def BT (a b : STerm) : Prop := ∀ n, BTn n a b

theorem BTn_symm : ∀ n {a b : STerm}, BTn n a b → BTn n b a
  | 0, _, _, _ => trivial
  | n + 1, _, _, h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨x, x', h1, h2, h3⟩ | ⟨x, y, x', y', h1, h2, h3, h4⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x', x, h2, h1, BTn_symm n h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x', y', x, y, h2, h1, BTn_symm n h3, BTn_symm n h4⟩))

theorem BTn_refl : ∀ n (a : STerm), BTn n a a
  | 0, _ => trivial
  | n + 1, a => by
    by_cases h : HasHead a
    · obtain ⟨V, hV⟩ := h
      rcases hV.isHead with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
      · exact Or.inr (Or.inl ⟨hV, hV⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨x, x, hV, hV, BTn_refl n x⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, y, x, y, hV, hV, BTn_refl n x, BTn_refl n y⟩))
    · exact Or.inl ⟨h, h⟩

theorem BT.symm {a b : STerm} (h : BT a b) : BT b a := fun n => BTn_symm n (h n)

theorem BT.refl (a : STerm) : BT a a := fun n => BTn_refl n a

theorem BTn_none {n : ℕ} {a b : STerm} (h : BTn (n + 1) a b) (ha : ¬ HasHead a) : ¬ HasHead b := by
  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨x, x', h1, _, _⟩ | ⟨x, y, x', y', h1, _, _, _⟩
  · exact h2
  all_goals exact absurd ⟨_, h1⟩ ha

theorem BTn_s {n : ℕ} {a b : STerm} (h : BTn (n + 1) a b) (ha : HEval a .s) : HEval b .s := by
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨x, x', h1, _, _⟩ | ⟨x, y, x', y', h1, _, _, _⟩
  · exact absurd ⟨_, ha⟩ h1
  · exact h2
  · cases HEval.deterministic ha h1
  · cases HEval.deterministic ha h1

theorem BTn_un {n : ℕ} {a b x : STerm} (h : BTn (n + 1) a b) (ha : HEval a (.app .s x)) :
    ∃ x', HEval b (.app .s x') ∧ BTn n x x' := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨x0, x', h1, h2, h3⟩ | ⟨x0, y, x', y', h1, _, _, _⟩
  · exact absurd ⟨_, ha⟩ h1
  · cases HEval.deterministic ha h1
  · cases HEval.deterministic ha h1; exact ⟨x', h2, h3⟩
  · cases HEval.deterministic ha h1

theorem BTn_bin {n : ℕ} {a b x y : STerm} (h : BTn (n + 1) a b)
    (ha : HEval a (.app (.app .s x) y)) :
    ∃ x' y', HEval b (.app (.app .s x') y') ∧ BTn n x x' ∧ BTn n y y' := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨x0, x', h1, _, _⟩ | ⟨x0, y0, x', y', h1, h2, h3, h4⟩
  · exact absurd ⟨_, ha⟩ h1
  · cases HEval.deterministic ha h1
  · cases HEval.deterministic ha h1
  · cases HEval.deterministic ha h1; exact ⟨x', y', h2, h3, h4⟩

theorem BT_none {a b : STerm} (h : BT a b) (ha : ¬ HasHead a) : ¬ HasHead b := BTn_none (h 1) ha

theorem BT_s {a b : STerm} (h : BT a b) (ha : HEval a .s) : HEval b .s := BTn_s (h 1) ha

theorem BT_un {a b x : STerm} (h : BT a b) (ha : HEval a (.app .s x)) :
    ∃ x', HEval b (.app .s x') ∧ BT x x' := by
  obtain ⟨x', hb, -⟩ := BTn_un (h 1) ha
  refine ⟨x', hb, fun n => ?_⟩
  obtain ⟨x'', hb', hn⟩ := BTn_un (h (n + 1)) ha
  cases HEval.deterministic hb hb'
  exact hn

theorem BT_bin {a b x y : STerm} (h : BT a b) (ha : HEval a (.app (.app .s x) y)) :
    ∃ x' y', HEval b (.app (.app .s x') y') ∧ BT x x' ∧ BT y y' := by
  obtain ⟨x', y', hb, -⟩ := BTn_bin (h 1) ha
  refine ⟨x', y', hb, fun n => ?_, fun n => ?_⟩
  · obtain ⟨x'', y'', hb', hn, -⟩ := BTn_bin (h (n + 1)) ha
    cases HEval.deterministic hb hb'
    exact hn
  · obtain ⟨x'', y'', hb', -, hn⟩ := BTn_bin (h (n + 1)) ha
    cases HEval.deterministic hb hb'
    exact hn

theorem BT_bin' {a b x y x' y' : STerm} (h : BT a b) (ha : HEval a (.app (.app .s x) y))
    (hb : HEval b (.app (.app .s x') y')) : BT x x' ∧ BT y y' := by
  obtain ⟨x'', y'', hb', h1, h2⟩ := BT_bin h ha
  cases HEval.deterministic hb hb'
  exact ⟨h1, h2⟩

theorem heval_T2 : HEval T2 (.app .s .s) := .nullary .s

theorem heval_G_zero : HEval (G 0) (.app (.app .s T2) T2) := heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))

theorem heval_G_succ (m : ℕ) : HEval (G (m + 1)) (.app (.app .s .s) (G m)) :=
  heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))

theorem not_BT_T2_s : ¬ BT T2 .s := by
  intro h
  obtain ⟨x', hx', -⟩ := BT_un h heval_T2
  cases HEval.deterministic hx' .s

theorem G_BT_inj : ∀ {i j : ℕ}, BT (G i) (G j) → i = j
  | 0, 0, _ => rfl
  | 0, j + 1, h => by
    have := (BT_bin' h heval_G_zero (heval_G_succ j)).1
    exact absurd this not_BT_T2_s
  | i + 1, 0, h => by
    have := (BT_bin' h.symm heval_G_zero (heval_G_succ i)).1
    exact absurd this not_BT_T2_s
  | i + 1, j + 1, h => by
    rw [G_BT_inj (BT_bin' h (heval_G_succ i) (heval_G_succ j)).2]

theorem G_inj {i j : ℕ} (h : G i = G j) : i = j := G_BT_inj (h ▸ BT.refl _)

theorem Z_inj {m n m' n' : ℕ} (h : Z m n = Z m' n') : m = m' ∧ n = n' := by
  injection h with h1 h2
  exact ⟨G_inj h1, G_inj h2⟩

def RayN : ℕ → STerm → STerm → Prop
  | 0, t, u => t = u
  | k + 1, t, u => ∃ y, RayStep y t ∧ RayN k y u

theorem RayN.det : ∀ {k : ℕ} {t u u' : STerm}, RayN k t u → RayN k t u' → u = u'
  | 0, _, _, _, h, h' => h.symm.trans h'
  | _ + 1, _, _, _, ⟨_, h1, h2⟩, ⟨_, h1', h2'⟩ => by
    cases rayStep_det h1 h1'
    exact RayN.det h2 h2'

theorem RayN.add : ∀ {k l : ℕ} {t u v : STerm}, RayN k t u → RayN l u v → RayN (k + l) t v
  | 0, l, t, u, v, h, h' => by
    simp only [RayN] at h; subst h; simpa using h'
  | k + 1, l, t, u, v, ⟨y, h1, h2⟩, h' => by
    rw [Nat.add_right_comm]
    exact ⟨y, h1, RayN.add h2 h'⟩

theorem RayN.succ' : ∀ {k : ℕ} {t u y : STerm}, RayN k t u → RayStep y u → RayN (k + 1) t y
  | 0, t, u, y, h, h' => by simp only [RayN] at h; subst h; exact ⟨y, h', rfl⟩
  | k + 1, t, u, y, ⟨w, h1, h2⟩, h' => ⟨w, h1, RayN.succ' h2 h'⟩

theorem RayN.split : ∀ {k l : ℕ} {t v : STerm}, RayN (k + l) t v → ∃ u, RayN k t u ∧ RayN l u v
  | 0, l, t, v, h => ⟨t, rfl, by simpa using h⟩
  | k + 1, l, t, v, h => by
    rw [Nat.add_right_comm] at h
    obtain ⟨y, h1, h2⟩ := h
    obtain ⟨u, hu, hv⟩ := RayN.split h2
    exact ⟨u, ⟨y, h1, hu⟩, hv⟩

theorem rayReach_iff {t u : STerm} : RayReach t u ↔ ∃ k, RayN k t u := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hs ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, RayN.succ' hk hs⟩
  · rintro ⟨k, hk⟩
    induction k generalizing t with
    | zero => simp only [RayN] at hk; subst hk; exact .refl
    | succ k ih =>
      obtain ⟨y, h1, h2⟩ := hk
      exact Relation.ReflTransGen.head h1 (ih h2)

theorem BT_rayN {f g : STerm} (h : BT f g) :
    ∀ {k : ℕ} {u : STerm}, RayN k f u → ∃ v, RayN k g v ∧ BT u v := by
  intro k
  induction k generalizing f g with
  | zero => intro u hu; simp only [RayN] at hu; subst hu; exact ⟨g, rfl, h⟩
  | succ k ih =>
    rintro u ⟨y, ⟨x, hx⟩, hk⟩
    obtain ⟨x', y', hg, -, hy⟩ := BT_bin h hx
    obtain ⟨v, hv, huv⟩ := ih hy hk
    exact ⟨v, ⟨y', ⟨x', hg⟩, hv⟩, huv⟩

theorem BT_rayStep {f g y : STerm} (h : BT f g) (hf : RayStep y f) :
    ∃ y', RayStep y' g ∧ BT y y' := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨x', y', hg, -, hy⟩ := BT_bin h hx
  exact ⟨y', ⟨x', hg⟩, hy⟩

def zstep : ℕ × ℕ → ℕ × ℕ
  | (0, n) => (n, n + 1)
  | (m + 1, n) => (m, n)

def zlab : ℕ × ℕ → ℕ
  | (0, n) => n + 1
  | (_ + 1, n) => n

def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + (n + 1)

def zclock (s : ℕ × ℕ) : ℤ := (s.1 : ℤ) - tri s.2

def Zs (s : ℕ × ℕ) : STerm := Z s.1 s.2

theorem heval_Zs (s : ℕ × ℕ) :
    HEval (Zs s) (.app (.app .s (G (zlab s))) (Zs (zstep s))) := by
  obtain ⟨m, n⟩ := s
  cases m with
  | zero => exact heval_Z_zero n
  | succ m => exact heval_Z_succ m n

theorem zclock_step (s : ℕ × ℕ) : zclock (zstep s) + 1 = zclock s := by
  obtain ⟨m, n⟩ := s
  cases m with
  | zero => simp [zstep, zclock, tri]; omega
  | succ m => simp [zstep, zclock]; omega

theorem rayN_Zs : ∀ (j : ℕ) (s : ℕ × ℕ), RayN j (Zs s) (Zs (zstep^[j] s))
  | 0, _ => rfl
  | j + 1, s => ⟨Zs (zstep s), ⟨_, heval_Zs s⟩, by
      rw [Function.iterate_succ_apply]; exact rayN_Zs j (zstep s)⟩

theorem zclock_iter : ∀ (j : ℕ) (s : ℕ × ℕ), zclock (zstep^[j] s) + j = zclock s
  | 0, _ => by simp
  | j + 1, s => by
    rw [Function.iterate_succ_apply, ← zclock_step s, ← zclock_iter j (zstep s)]
    push_cast; omega

theorem iter_pos : ∀ (j m n : ℕ), j ≤ m → zstep^[j] (m, n) = (m - j, n)
  | 0, m, n, _ => by simp
  | j + 1, m, n, h => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    simp only [zstep]
    rw [iter_pos j m' n (by omega)]
    congr 1; omega

theorem lab_pos_lt {j m n : ℕ} (h : j < m) : zlab (zstep^[j] (m, n)) = n := by
  rw [iter_pos j m n h.le]
  obtain ⟨k, hk⟩ : ∃ k, m - j = k + 1 := ⟨m - j - 1, by omega⟩
  rw [hk]; rfl

theorem lab_pos_eq (m n : ℕ) : zlab (zstep^[m] (m, n)) = n + 1 := by
  rw [iter_pos m m n le_rfl, Nat.sub_self]; rfl

theorem lab_zero_le {j n : ℕ} (h : j ≤ n) : zlab (zstep^[j] (0, n)) = n + 1 := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [Function.iterate_succ_apply]
    exact lab_pos_lt (by omega)

theorem lab_zero_eq (n : ℕ) : zlab (zstep^[n + 1] (0, n)) = n + 2 := by
  rw [Function.iterate_succ_apply]
  exact lab_pos_eq n (n + 1)

theorem zclock_of_lab {s s' : ℕ × ℕ} (h : ∀ j, zlab (zstep^[j] s) = zlab (zstep^[j] s')) :
    zclock s = zclock s' := by
  obtain ⟨m, n⟩ := s
  obtain ⟨m', n'⟩ := s'

  have key : ∀ m n m' n' : ℕ, (∀ j, zlab (zstep^[j] (m, n)) = zlab (zstep^[j] (m', n'))) →
      m = 0 → zclock (m, n) = zclock (m', n') := by
    intro m n m' n' h hm
    subst hm
    have h0 := h 0
    cases m' with
    | zero =>
      simp [zlab] at h0; subst h0; rfl
    | succ m' =>
      simp [zlab] at h0
      subst h0
      have hm : m' = n := by
        rcases lt_trichotomy m' n with hlt | heq | hgt
        · have := h (m' + 1)
          rw [lab_zero_le (by omega), lab_pos_eq] at this; omega
        · exact heq
        · have := h (n + 1)
          rw [lab_zero_eq, lab_pos_lt (by omega)] at this; omega
      subst hm
      simp [zclock, tri]
  by_cases hm : m = 0
  · exact key m n m' n' h hm
  by_cases hm' : m' = 0
  · exact (key m' n' m n (fun j => (h j).symm) hm').symm
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m' = b + 1 := ⟨m' - 1, by omega⟩
  have h0 := h 0
  simp [zlab] at h0
  subst h0
  have : a = b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have := h (a + 1)
      rw [lab_pos_eq, lab_pos_lt (by omega)] at this; omega
    · exact heq
    · have := h (b + 1)
      rw [lab_pos_eq, lab_pos_lt (by omega)] at this; omega
  subst this; rfl

theorem zclock_BT {s s' : ℕ × ℕ} (h : BT (Zs s) (Zs s')) : zclock s = zclock s' := by
  apply zclock_of_lab
  intro j
  obtain ⟨v, hv, huv⟩ := BT_rayN h (rayN_Zs j s)
  cases RayN.det hv (rayN_Zs j s')
  exact G_BT_inj (BT_bin' huv (heval_Zs _) (heval_Zs _)).1

def RayFin (f : STerm) : Prop := ∃ k u, RayN k f u ∧ ¬ ∃ y, RayStep y u

def RayZ (f : STerm) : Prop := ∃ k s, RayN k f (Zs s)

theorem not_rayFin_Zs (s : ℕ × ℕ) : ¬ RayFin (Zs s) := by
  rintro ⟨k, u, hk, hu⟩
  cases RayN.det hk (rayN_Zs k s)
  exact hu ⟨_, _, heval_Zs _⟩

theorem not_rayFin_of_rayZ {f : STerm} (h : RayZ f) : ¬ RayFin f := by
  rintro ⟨k, u, hk, hu⟩
  obtain ⟨l, s, hl⟩ := h
  rcases le_total k l with hkl | hlk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
    obtain ⟨u', hu', hd⟩ := RayN.split hl
    cases RayN.det hk hu'
    cases d with
    | zero => simp only [RayN] at hd; subst hd; exact hu ⟨_, _, heval_Zs _⟩
    | succ d => obtain ⟨y, hy, -⟩ := hd; exact hu ⟨y, hy⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlk
    obtain ⟨u', hu', hd⟩ := RayN.split hk
    cases RayN.det hl hu'
    exact not_rayFin_Zs s ⟨d, u, hd, hu⟩

theorem rayFin_or_rayZ (f : STerm) : RayFin f ∨ RayZ f := by
  by_cases h : RayFin f
  · exact Or.inl h
  · right
    have hinf : ∀ u, RayReach f u → ∃ y, RayStep y u := by
      intro u hu
      obtain ⟨k, hk⟩ := rayReach_iff.1 hu
      by_contra hn
      exact h ⟨k, u, hk, hn⟩
    obtain ⟨u, hu, m, n, rfl⟩ := ray_classification f hinf
    obtain ⟨k, hk⟩ := rayReach_iff.1 hu
    exact ⟨k, (m, n), hk⟩

theorem zentry_clock {f : STerm} {k l : ℕ} {s t : ℕ × ℕ} (hk : RayN k f (Zs s))
    (hl : RayN l f (Zs t)) : (k : ℤ) + zclock s = l + zclock t := by
  wlog hkl : k ≤ l generalizing k l s t
  · exact (this hl hk (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  obtain ⟨u, hu, hd⟩ := RayN.split hl
  cases RayN.det hk hu
  have e := RayN.det hd (rayN_Zs d s)
  have : t = zstep^[d] s := by
    obtain ⟨h1, h2⟩ := Z_inj e
    exact Prod.ext h1 h2
  subst this
  have := zclock_iter d s
  push_cast; omega

theorem rayFin_len {f u v : STerm} {k l : ℕ} (hk : RayN k f u) (hu : ¬ ∃ y, RayStep y u)
    (hl : RayN l f v) (hv : ¬ ∃ y, RayStep y v) : k = l := by
  wlog hkl : k ≤ l generalizing k l u v
  · exact (this hl hv hk hu (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  obtain ⟨w, hw, hd⟩ := RayN.split hl
  cases RayN.det hk hw
  cases d with
  | zero => rfl
  | succ d => obtain ⟨y, hy, -⟩ := hd; exact absurd ⟨y, hy⟩ hu

open Classical in

noncomputable def clock (f : STerm) : ℤ :=
  if h : RayZ f then (Classical.choose h : ℕ) + zclock (Classical.choose (Classical.choose_spec h))
  else if h' : RayFin f then (Classical.choose h' : ℕ) else 0

theorem clock_Z {f : STerm} {k : ℕ} {s : ℕ × ℕ} (h : RayN k f (Zs s)) :
    clock f = k + zclock s := by
  have hz : RayZ f := ⟨k, s, h⟩
  rw [clock, dite_eq_left_of_eq_true (eq_true hz)]
  exact zentry_clock (Classical.choose_spec (Classical.choose_spec hz)) h

theorem clock_fin {f u : STerm} {k : ℕ} (h : RayN k f u) (hu : ¬ ∃ y, RayStep y u) :
    clock f = k := by
  have hf : RayFin f := ⟨k, u, h, hu⟩
  have hz : ¬ RayZ f := fun hz => not_rayFin_of_rayZ hz hf
  rw [clock, dite_eq_right_of_eq_false (eq_false hz), dite_eq_left_of_eq_true (eq_true hf)]
  obtain ⟨u', hu', hn⟩ := Classical.choose_spec hf
  rw [rayFin_len hu' hn h hu]

theorem clock_step {f y : STerm} (h : RayStep y f) :
    (RayFin f ↔ RayFin y) ∧ clock f = clock y + 1 := by
  rcases rayFin_or_rayZ y with ⟨k, u, hk, hu⟩ | ⟨k, s, hk⟩
  · have hf : RayN (k + 1) f u := ⟨y, h, hk⟩
    refine ⟨⟨fun _ => ⟨k, u, hk, hu⟩, fun _ => ⟨k + 1, u, hf, hu⟩⟩, ?_⟩
    rw [clock_fin hf hu, clock_fin hk hu]; push_cast; omega
  · have hf : RayN (k + 1) f (Zs s) := ⟨y, h, hk⟩
    refine ⟨⟨fun hf' => absurd hf' (not_rayFin_of_rayZ ⟨_, _, hf⟩),
      fun hy => absurd hy (not_rayFin_of_rayZ ⟨_, _, hk⟩)⟩, ?_⟩
    rw [clock_Z hf, clock_Z hk]; push_cast; omega

theorem clock_rayN {f u : STerm} : ∀ {k : ℕ}, RayN k f u → clock f = clock u + k := by
  intro k
  induction k generalizing f with
  | zero => intro h; simp only [RayN] at h; subst h; simp
  | succ k ih =>
    rintro ⟨y, hy, hk⟩
    rw [(clock_step hy).2, ih hk]; push_cast; omega

theorem BT_rayFin {f g : STerm} (h : BT f g) (hf : RayFin f) : RayFin g := by
  obtain ⟨k, u, hk, hu⟩ := hf
  obtain ⟨v, hv, huv⟩ := BT_rayN h hk
  refine ⟨k, v, hv, fun ⟨y, hy⟩ => hu ?_⟩
  obtain ⟨y', hy', -⟩ := BT_rayStep huv.symm hy
  exact ⟨y', hy'⟩

theorem clock_BT {f g : STerm} (h : BT f g) : (RayFin f ↔ RayFin g) ∧ clock f = clock g := by
  refine ⟨⟨BT_rayFin h, BT_rayFin h.symm⟩, ?_⟩
  rcases rayFin_or_rayZ f with ⟨k, u, hk, hu⟩ | ⟨k, s, hk⟩
  · obtain ⟨v, hv, huv⟩ := BT_rayN h hk
    have hv' : ¬ ∃ y, RayStep y v := fun ⟨y, hy⟩ => hu (by
      obtain ⟨y', hy', -⟩ := BT_rayStep huv.symm hy; exact ⟨y', hy'⟩)
    rw [clock_fin hk hu, clock_fin hv hv']
  · rcases rayFin_or_rayZ g with hg | ⟨l, t, hl⟩
    · exact absurd (BT_rayFin h.symm hg) (not_rayFin_of_rayZ ⟨k, s, hk⟩)
    ·
      have hf' : RayN (k + l) f (Zs (zstep^[l] s)) := RayN.add hk (rayN_Zs l s)
      have hg' : RayN (l + k) g (Zs (zstep^[k] t)) := RayN.add hl (rayN_Zs k t)
      rw [Nat.add_comm] at hg'
      obtain ⟨v, hv, huv⟩ := BT_rayN h hf'
      cases RayN.det hv hg'
      rw [clock_Z hf', clock_Z hg', zclock_BT huv]

theorem not_BT_rayN {f u : STerm} {k : ℕ} (hk : RayN (k + 1) f u) : ¬ BT f u := by
  intro h
  have := clock_rayN hk
  rw [(clock_BT h).2] at this
  push_cast at this; omega

theorem not_BT_ray_of_clock {f g u : STerm} {k : ℕ} (hfg : ¬ BT f g) (hc : clock g ≤ clock f)
    (hk : RayN k g u) : ¬ BT f u := by
  intro h
  cases k with
  | zero => simp only [RayN] at hk; subst hk; exact hfg h
  | succ k =>
    have h1 := clock_rayN hk
    have h2 := (clock_BT h).2
    push_cast at h1; omega

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem

def HeadRel (R : STerm → STerm → Prop) (V W : STerm) : Prop :=
  (V = .s ∧ W = .s) ∨ (∃ x x', V = .app .s x ∧ W = .app .s x' ∧ R x x') ∨
  (∃ x y x' y', V = .app (.app .s x) y ∧ W = .app (.app .s x') y' ∧ R x x' ∧ R y y')

theorem HeadRel.mono {R R' : STerm → STerm → Prop} (hR : ∀ a b, R a b → R' a b) {V W : STerm}
    (h : HeadRel R V W) : HeadRel R' V W := by
  rcases h with h | ⟨x, x', h1, h2, h3⟩ | ⟨x, y, x', y', h1, h2, h3, h4⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨x, x', h1, h2, hR _ _ h3⟩)
  · exact Or.inr (Or.inr ⟨x, y, x', y', h1, h2, hR _ _ h3, hR _ _ h4⟩)

theorem BTn_of_headRel {n : ℕ} {u v V W : STerm} (hu : HEval u V) (hv : HEval v W)
    (h : HeadRel (BTn n) V W) : BTn (n + 1) u v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, x', rfl, rfl, h3⟩ | ⟨x, y, x', y', rfl, rfl, h3, h4⟩
  · exact Or.inr (Or.inl ⟨hu, hv⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, x', hu, hv, h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, y, x', y', hu, hv, h3, h4⟩))

theorem BT_heval {u v V : STerm} (h : BT u v) (hu : HEval u V) :
    ∃ W, HEval v W ∧ HeadRel BT V W := by
  rcases hu.isHead with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
  · exact ⟨_, BT_s h hu, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨x', hv, hx⟩ := BT_un h hu
    exact ⟨_, hv, Or.inr (Or.inl ⟨x, x', rfl, rfl, hx⟩)⟩
  · obtain ⟨x', y', hv, hx, hy⟩ := BT_bin h hu
    exact ⟨_, hv, Or.inr (Or.inr ⟨x, y, x', y', rfl, rfl, hx, hy⟩)⟩

theorem not_conv_Sx_Sxy {x a b : STerm} : ¬ Conv (.app .s x) (.app (.app .s a) b) := by
  intro h
  obtain ⟨c, h1, h2⟩ := conv_iff_join.1 h
  obtain ⟨x', rfl, -⟩ := redStar_Sx_inv h1
  obtain ⟨a', b', e, -, -⟩ := redStar_Sxy_inv h2
  injection e with e1
  cases e1

theorem conv_headRel {V W : STerm} (hV : IsHead V) (hW : IsHead W) (h : Conv V W) :
    HeadRel Conv V W := by
  rcases hV with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> rcases hW with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · cases conv_s_iff.1 h.symm
  · cases conv_s_iff.1 h.symm
  · cases conv_s_iff.1 h
  · exact Or.inr (Or.inl ⟨x, a, rfl, rfl, conv_Sx_iff.1 h⟩)
  · exact absurd h not_conv_Sx_Sxy
  · cases conv_s_iff.1 h
  · exact absurd h.symm not_conv_Sx_Sxy
  · exact Or.inr (Or.inr ⟨x, y, a, b, rfl, rfl, conv_Sxy_iff.1 h⟩)

theorem conv_BTn : ∀ n {a b : STerm}, Conv a b → BTn n a b
  | 0, _, _, _ => trivial
  | n + 1, a, b, h => by
    by_cases ha : HasHead a
    · obtain ⟨V, hV⟩ := ha
      obtain ⟨W, hW, hVW⟩ := heval_conv h hV
      exact BTn_of_headRel hV hW
        ((conv_headRel hV.isHead hW.isHead hVW).mono fun _ _ => conv_BTn n)
    · refine Or.inl ⟨ha, fun ⟨W, hW⟩ => ha ?_⟩
      obtain ⟨V, hV, -⟩ := heval_conv h.symm hW
      exact ⟨V, hV⟩

theorem conv_BT {a b : STerm} (h : Conv a b) : BT a b := fun n => conv_BTn n h

inductive HC : STerm → STerm → Prop
  | base {a b : STerm} : BT a b → HC a b
  | app {a b c d : STerm} : HC a b → HC c d → HC (.app a c) (.app b d)

theorem HC.symm {a b : STerm} (h : HC a b) : HC b a := by
  induction h with
  | base h => exact .base h.symm
  | app _ _ ih1 ih2 => exact .app ih1 ih2

theorem HC_heval {u V : STerm} (hu : HEval u V) :
    ∀ {v : STerm}, HC u v → ∃ W, HEval v W ∧ HeadRel HC V W := by
  induction hu with
  | s =>
    intro v h
    cases h with
    | base h => exact ⟨_, BT_s h .s, Or.inl ⟨rfl, rfl⟩⟩
  | @nullary f z hf ih =>
    intro v h
    cases h with
    | base h =>
      obtain ⟨W, hW, hr⟩ := BT_heval h (.nullary hf)
      exact ⟨W, hW, hr.mono fun _ _ => .base⟩
    | app h1 h2 =>
      obtain ⟨W, hW, hr⟩ := ih h1
      rcases hr with ⟨-, rfl⟩ | ⟨x, x', e, -⟩ | ⟨x, y, x', y', e, -⟩
      · exact ⟨_, .nullary hW, Or.inr (Or.inl ⟨_, _, rfl, rfl, h2⟩)⟩
      · cases e
      · cases e
  | @unary f x z hf ih =>
    intro v h
    cases h with
    | base h =>
      obtain ⟨W, hW, hr⟩ := BT_heval h (.unary hf)
      exact ⟨W, hW, hr.mono fun _ _ => .base⟩
    | app h1 h2 =>
      obtain ⟨W, hW, hr⟩ := ih h1
      rcases hr with ⟨e, -⟩ | ⟨x0, x', e, rfl, hx⟩ | ⟨x0, y, x', y', e, -⟩
      · cases e
      · cases e
        exact ⟨_, .unary hW, Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, hx, h2⟩)⟩
      · cases e
  | @jump f x y z V hf hV ihf ihV =>
    intro v h
    cases h with
    | base h =>
      obtain ⟨W, hW, hr⟩ := BT_heval h (.jump hf hV)
      exact ⟨W, hW, hr.mono fun _ _ => .base⟩
    | app h1 h2 =>
      obtain ⟨W, hW, hr⟩ := ihf h1
      rcases hr with ⟨e, -⟩ | ⟨x0, x', e, -⟩ | ⟨x0, y0, x', y', e, rfl, hx, hy⟩
      · cases e
      · cases e
      · cases e
        obtain ⟨W', hW', hr'⟩ := ihV (HC.app (.app hx h2) (.app hy h2))
        exact ⟨W', .jump hW hW', hr'⟩

theorem HC_BTn : ∀ n {u v : STerm}, HC u v → BTn n u v
  | 0, _, _, _ => trivial
  | n + 1, u, v, h => by
    by_cases hu : HasHead u
    · obtain ⟨V, hV⟩ := hu
      obtain ⟨W, hW, hr⟩ := HC_heval hV h
      exact BTn_of_headRel hV hW (hr.mono fun _ _ => HC_BTn n)
    · refine Or.inl ⟨hu, fun ⟨W, hW⟩ => hu ?_⟩
      obtain ⟨V, hV, -⟩ := HC_heval hW h.symm
      exact ⟨V, hV⟩

theorem HC_BT {u v : STerm} (h : HC u v) : BT u v := fun n => HC_BTn n h

theorem BT_app {a b c d : STerm} (h1 : BT a b) (h2 : BT c d) : BT (.app a c) (.app b d) :=
  HC_BT (.app (.base h1) (.base h2))

theorem BT.trans {a b c : STerm} (h1 : BT a b) (h2 : BT b c) : BT a c := by
  suffices ∀ n {a b c : STerm}, BTn n a b → BTn n b c → BTn n a c from fun n => this n (h1 n) (h2 n)
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro a b c h1 h2
    rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨x, x', h1, h1', h1''⟩ | ⟨x, y, x', y', h1, h1', h3, h4⟩
    · exact Or.inl ⟨h1, BTn_none h2 h1'⟩
    · exact Or.inr (Or.inl ⟨h1, BTn_s h2 h1'⟩)
    · obtain ⟨x'', hc, hx⟩ := BTn_un h2 h1'
      exact Or.inr (Or.inr (Or.inl ⟨x, x'', h1, hc, ih h1'' hx⟩))
    · obtain ⟨x'', y'', hc, hx, hy⟩ := BTn_bin h2 h1'
      exact Or.inr (Or.inr (Or.inr ⟨x, y, x'', y'', h1, hc, ih h3 hx, ih h4 hy⟩))

def RJ (t' t : STerm) : Prop :=
  ∃ f z x y, t = .app f z ∧ HEval f (.app (.app .s x) y) ∧ t' = .app (.app x z) (.app y z)

theorem rj_app {t' f z : STerm} :
    RJ t' (.app f z) ↔ ∃ x y, HEval f (.app (.app .s x) y) ∧ t' = .app (.app x z) (.app y z) := by
  constructor
  · rintro ⟨f', z', x, y, e, h1, h2⟩
    injection e with e1 e2
    subst e1 e2
    exact ⟨x, y, h1, h2⟩
  · rintro ⟨x, y, h1, h2⟩
    exact ⟨f, z, x, y, rfl, h1, h2⟩

theorem rj_det {t t1 t2 : STerm} (h1 : RJ t1 t) (h2 : RJ t2 t) : t1 = t2 := by
  obtain ⟨f, z, x, y, rfl, hf, rfl⟩ := h1
  obtain ⟨x', y', hf', rfl⟩ := rj_app.1 h2
  cases HEval.deterministic hf hf'
  rfl

theorem not_rj_s {t' : STerm} : ¬ RJ t' .s := by
  rintro ⟨f, z, x, y, e, -⟩
  cases e

theorem acc_none {f z : STerm} (h : ∀ x y, ¬ HEval f (.app (.app .s x) y)) : Acc RJ (.app f z) :=
  ⟨_, fun _ ht => by obtain ⟨x, y, hf, -⟩ := rj_app.1 ht; exact absurd hf (h x y)⟩

theorem acc_next {f z x y : STerm} (hf : HEval f (.app (.app .s x) y))
    (h : Acc RJ (.app (.app x z) (.app y z))) : Acc RJ (.app f z) :=
  ⟨_, fun _ ht => by rw [rj_det ht ⟨f, z, x, y, rfl, hf, rfl⟩]; exact h⟩

theorem acc_headless {f z : STerm} (h : ¬ HasHead f) : Acc RJ (.app f z) :=
  acc_none fun _ _ hf => h ⟨_, hf⟩

theorem acc_nr {q w R : STerm} (hw : ¬ IsTower w) (hq : ¬ Ready q) :
    Acc RJ (.app (.app q w) R) :=
  acc_headless fun h => hq ((has_head_iff_ready hw).1 h)

theorem acc_of_heval {t V : STerm} (h : HEval t V) : Acc RJ t := by
  induction h with
  | s => exact ⟨_, fun _ h => absurd h not_rj_s⟩
  | nullary hf => exact acc_none fun x y h => by cases HEval.deterministic hf h
  | unary hf => exact acc_none fun x y h => by cases HEval.deterministic hf h
  | jump hf _ _ ih => exact acc_next hf ih

theorem heval_lit (x y : STerm) : HEval (.app (.app .s x) y) (.app (.app .s x) y) :=
  heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))

theorem acc_tower : ∀ (k : ℕ) (w R : STerm), Acc RJ (.app (.app (tower k) w) R)
  | 0, w, R => acc_none fun x y h => by
      have := HEval.deterministic h (.nullary .s : HEval (.app .s w) _)
      injection this with e
      cases e
  | k + 1, w, R => acc_next (heval_lit _ _) (acc_tower k R (.app w R))

theorem wide_of_Sa {a : STerm} (h : ¬ IsTower (.app .s a)) : ¬ IsTower a :=
  fun ⟨k, hk⟩ => h ⟨k + 1, by rw [hk]; rfl⟩

theorem not_ready_qseq {v b : STerm} (hv : ¬ IsTower v) (j : ℕ) :
    ¬ Ready (qseq v (.app b v) (j + 2)) := by
  intro h
  have e : qseq v (.app b v) (j + 2) = .app (qseq v (.app b v) j) (qseq v (.app b v) (j + 1)) := rfl
  rw [e, ready_app_iff (qseq_wide hv (j + 1))] at h
  exact qseq_wide hv j h

theorem heval_tower_app {u v b : STerm} {k : ℕ} (hu : HEval u (.app (.app .s (tower k)) b)) :
    HEval (.app u v) (.app (.app .s (qseq v (.app b v) k)) (qseq v (.app b v) (k + 1))) := by
  rw [jump_iff hu, ← jump_iff (heval_lit (tower k) b)]
  exact heval_tower k b v

theorem acc_dull : ∀ (n : ℕ) (u v w : STerm), leaves u = n → ¬ IsTower u → ¬ IsTower v →
    ¬ IsTower w → ¬ Ready v → ¬ Ready w → Acc RJ (.app (.app u v) w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u v w hn hu hv hw hvr hwr
  by_cases hb : ∃ x y, HEval (.app u v) (.app (.app .s x) y)
  swap
  · push Not at hb; exact acc_none hb
  obtain ⟨x, y, hxy⟩ := hb
  have hr : Ready u := (has_head_iff_ready hv).1 ⟨_, hxy⟩
  rcases hr with rfl | ⟨a, rfl⟩ | ⟨k, b, hk⟩
  · exact absurd rfl (ne_s_of_wide hu)
  ·
    refine acc_next (heval_lit a v) (ih (leaves a) ?_ a w (.app v w) rfl (wide_of_Sa hu) hw
      (wide_app hw) hwr ?_)
    · rw [← hn]; simp [leaves]
    · rw [ready_app_iff hw]; exact hv
  · refine acc_next (heval_tower_app hk) ?_
    rcases k with _ | _ | j
    · exact acc_nr hw hvr
    ·
      show Acc RJ (.app (.app (.app b v) w) _)
      by_cases hbt : IsTower b
      · obtain ⟨r, rfl⟩ := hbt
        cases r with
        | zero => exact acc_next (heval_lit v w) (acc_nr (wide_app hw) hvr)
        | succ r =>
          refine acc_next (heval_tower r v w) (acc_nr (wide_app hw) ?_)
          rcases r with _ | _ | j
          · exact hwr
          · show ¬ Ready (.app v w)
            rw [ready_app_iff hw]; exact hv
          · exact not_ready_qseq hw j
      · exact acc_headless fun ⟨V, hV⟩ => three_wide_no_head hV _ _ _ rfl hbt hv hw
    · exact acc_nr hw (not_ready_qseq hv j)

theorem acc_wide3 {u v w : STerm} (hu : ¬ IsTower u) (hv : ¬ IsTower v) (hw : ¬ IsTower w) :
    Acc RJ (.app (.app u v) w) := by
  by_cases hb : ∃ x y, HEval (.app u v) (.app (.app .s x) y)
  swap
  · push Not at hb; exact acc_none hb
  obtain ⟨x, y, hxy⟩ := hb
  obtain ⟨x0, y0, e, hx, hy⟩ := wide_wide_head hxy hu hv
  cases e
  refine acc_next hxy ?_
  by_cases hb' : ∃ x' y', HEval (.app x w) (.app (.app .s x') y')
  swap
  · push Not at hb'; exact acc_none hb'
  obtain ⟨x', y', hxy'⟩ := hb'
  obtain ⟨x1, y1, e, hx', hy'⟩ := wide_wide_head hxy' hx hw
  cases e
  refine acc_next hxy' (acc_dull _ x' (.app y w) (.app y' (.app y w)) rfl hx' (wide_app hw)
    (wide_app (wide_app hw)) ?_ ?_)
  · rw [ready_app_iff hw]; exact hy
  · rw [ready_app_iff (wide_app hw)]; exact hy'

theorem acc_wide_arg {f z : STerm} (hz : ¬ IsTower z) : Acc RJ (.app f z) := by
  by_cases hb : ∃ x y, HEval f (.app (.app .s x) y)
  swap
  · push Not at hb; exact acc_none hb
  obtain ⟨x, y, hf⟩ := hb
  refine acc_next hf ?_
  by_cases hx : IsTower x
  · obtain ⟨k, rfl⟩ := hx; exact acc_tower k z _
  · exact acc_wide3 hx hz (wide_app hz)

theorem acc_tall_arg {f z : STerm} (hzs : z ≠ .s) : Acc RJ (.app f z) := by
  by_cases hb : ∃ x y, HEval f (.app (.app .s x) y)
  swap
  · push Not at hb; exact acc_none hb
  obtain ⟨x, y, hf⟩ := hb
  refine acc_next hf ?_
  by_cases hy : y = .s
  · subst hy
    by_cases hb' : ∃ x' y', HEval (.app x z) (.app (.app .s x') y')
    swap
    · push Not at hb'; exact acc_none hb'
    obtain ⟨x1, y1, hxz⟩ := hb'
    refine acc_next hxz (acc_wide_arg (wide_app_left ?_))
    rintro rfl
    have e := heval_SpS_iff.1 hxz
    injection e with _ e2
    exact hzs e2
  · exact acc_wide_arg (wide_app_left hy)

theorem acc_Sarg (f : STerm) : Acc RJ (.app f .s) := by
  by_cases hb : ∃ x y, HEval f (.app (.app .s x) y)
  swap
  · push Not at hb; exact acc_none hb
  obtain ⟨x, y, hf⟩ := hb
  refine acc_next hf ?_
  by_cases hy : y = .s
  · subst hy; exact acc_tall_arg (by simp)
  · exact acc_wide_arg (wide_app_left hy)

theorem rj_acc : ∀ t, Acc RJ t
  | .s => ⟨_, fun _ h => absurd h not_rj_s⟩
  | .app f z => by
    by_cases hz : IsTower z
    · obtain ⟨k, rfl⟩ := hz
      cases k with
      | zero => exact acc_Sarg f
      | succ k => exact acc_tall_arg (by simp [tower])
    · exact acc_wide_arg hz

theorem rj_wf : WellFounded RJ := ⟨rj_acc⟩

def JN : ℕ → STerm → Prop
  | 0, t => ¬ ∃ t', RJ t' t
  | k + 1, t => ∃ t', RJ t' t ∧ JN k t'

theorem JN_exists (t : STerm) : ∃ k, JN k t := by
  induction rj_acc t with
  | intro t _ ih =>
    by_cases h : ∃ t', RJ t' t
    · obtain ⟨t', ht'⟩ := h
      obtain ⟨k, hk⟩ := ih t' ht'
      exact ⟨k + 1, t', ht', hk⟩
    · exact ⟨0, h⟩

theorem JN_unique : ∀ {k l : ℕ} {t : STerm}, JN k t → JN l t → k = l
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, h, ⟨t', ht, _⟩ => absurd ⟨t', ht⟩ h
  | _ + 1, 0, _, ⟨t', ht, _⟩, h => absurd ⟨t', ht⟩ h
  | _ + 1, _ + 1, _, ⟨t1, h1, h1'⟩, ⟨t2, h2, h2'⟩ => by
    cases rj_det h1 h2
    rw [JN_unique h1' h2']

noncomputable def hcount (t : STerm) : ℕ := Classical.choose (JN_exists t)

theorem hcount_spec (t : STerm) : JN (hcount t) t := Classical.choose_spec (JN_exists t)

theorem hcount_eq {t : STerm} {k : ℕ} (h : JN k t) : hcount t = k := JN_unique (hcount_spec t) h

theorem hcount_rj {t t' : STerm} (h : RJ t' t) : hcount t = hcount t' + 1 :=
  hcount_eq ⟨t', h, hcount_spec t'⟩

theorem JN_HC : ∀ {k : ℕ} {f z f' z' : STerm}, HC f f' → HC z z' →
    JN k (.app f z) → JN k (.app f' z')
  | 0, f, z, f', z', hf, _, h => by
    rintro ⟨t', ht'⟩
    obtain ⟨x', y', hx', -⟩ := rj_app.1 ht'
    obtain ⟨W, hW, hr⟩ := HC_heval hx' hf.symm
    rcases hr with ⟨e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, x, y, -, rfl, -⟩
    · cases e
    · cases e
    · exact h ⟨_, rj_app.2 ⟨x, y, hW, rfl⟩⟩
  | k + 1, f, z, f', z', hf, hz, ⟨t1, h1, h1'⟩ => by
    obtain ⟨x, y, hxy, rfl⟩ := rj_app.1 h1
    obtain ⟨W, hW, hr⟩ := HC_heval hxy hf
    rcases hr with ⟨e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, x', y', e, rfl, hx, hy⟩
    · cases e
    · cases e
    · cases e
      exact ⟨_, rj_app.2 ⟨x', y', hW, rfl⟩, JN_HC (.app hx hz) (.app hy hz) h1'⟩

theorem hcount_BT {f z f' z' : STerm} (hf : BT f f') (hz : BT z z') :
    hcount (.app f z) = hcount (.app f' z') :=
  (hcount_eq (JN_HC (.base hf) (.base hz) (hcount_spec _))).symm

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem

abbrev Edge := STerm × STerm

inductive PW (E : Edge → Edge → Prop) : List Edge → List Edge → Prop
  | nil : PW E [] []
  | cons {a b : Edge} {A B : List Edge} : E a b → PW E A B → PW E (a :: A) (b :: B)

theorem PW.length {E : Edge → Edge → Prop} {A B : List Edge} (h : PW E A B) :
    A.length = B.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem PW.append {E : Edge → Edge → Prop} {A B C D : List Edge} (h1 : PW E A B) (h2 : PW E C D) :
    PW E (A ++ C) (B ++ D) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

theorem PW.split {E : Edge → Edge → Prop} : ∀ {A B C D : List Edge}, A.length = B.length →
    PW E (A ++ C) (B ++ D) → PW E A B ∧ PW E C D
  | [], [], _, _, _, h => ⟨.nil, h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _, _, hl, h => by
    cases h with
    | cons h1 h2 =>
      obtain ⟨h3, h4⟩ := PW.split (by simpa using hl) h2
      exact ⟨.cons h1 h3, h4⟩

theorem PW.imp {E E' : Edge → Edge → Prop} (hE : ∀ a b, E a b → E' a b) {A B : List Edge}
    (h : PW E A B) : PW E' A B := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (hE _ _ h) ih

theorem PW.flip {E : Edge → Edge → Prop} {A B : List Edge} (h : PW E A B) :
    PW (fun a b => E b a) B A := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem PW.trans {E : Edge → Edge → Prop} (hE : ∀ a b c, E a b → E b c → E a c) :
    ∀ {A B C : List Edge}, PW E A B → PW E B C → PW E A C
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 h2, .cons h3 h4 => .cons (hE _ _ _ h1 h3) (PW.trans hE h2 h4)

theorem PW.refl {E : Edge → Edge → Prop} (hE : ∀ a, E a a) : ∀ A : List Edge, PW E A A
  | [] => .nil
  | _ :: A => .cons (hE _) (PW.refl hE A)

inductive SpTree
  | leaf
  | node (l r : SpTree)

def SpTree.join : SpTree → SpTree → SpTree
  | .leaf, u => u
  | .node l r, .leaf => .node l r
  | .node l r, .node l' r' => .node (SpTree.join l l') (SpTree.join r r')

inductive Exp : SpTree → Edge → List Edge → Prop
  | leaf (e : Edge) : Exp .leaf e [e]
  | node {l r : SpTree} {f z x y : STerm} {P Q : List Edge} :
      HEval f (.app (.app .s x) y) → Exp r (.app x z, .app y z) P → Exp l (y, z) Q →
      Exp (.node l r) (f, z) (P ++ Q)

inductive RefL : List Edge → List Edge → Prop
  | nil : RefL [] []
  | cons {t : SpTree} {e : Edge} {P L Q : List Edge} : Exp t e P → RefL L Q → RefL (e :: L) (P ++ Q)

theorem Exp.ne_nil {t : SpTree} {e : Edge} {P : List Edge} (h : Exp t e P) : P ≠ [] := by
  cases h with
  | leaf => simp
  | node _ h1 _ =>
    have := h1.ne_nil
    intro e; simp_all

theorem RefL.refl : ∀ L : List Edge, RefL L L
  | [] => .nil
  | e :: L => by simpa using (RefL.cons (Exp.leaf e) (RefL.refl L))

theorem RefL.single {t : SpTree} {e : Edge} {P : List Edge} (h : Exp t e P) : RefL [e] P := by
  simpa using RefL.cons h .nil

theorem RefL.append {A B C D : List Edge} (h1 : RefL A C) (h2 : RefL B D) :
    RefL (A ++ B) (C ++ D) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => rw [List.append_assoc]; exact .cons h ih

theorem RefL.append_inv : ∀ {A B C : List Edge}, RefL (A ++ B) C →
    ∃ C1 C2, C = C1 ++ C2 ∧ RefL A C1 ∧ RefL B C2
  | [], _, C, h => ⟨[], C, rfl, .nil, h⟩
  | e :: A, B, _, h => by
    cases h with
    | cons he hr =>
      obtain ⟨C1, C2, rfl, h1, h2⟩ := RefL.append_inv hr
      exact ⟨_ ++ C1, C2, by simp, .cons he h1, h2⟩

theorem RefL.single_inv {e : Edge} {C : List Edge} (h : RefL [e] C) : ∃ t, Exp t e C := by
  cases h with
  | cons he hr => cases hr; exact ⟨_, by simpa using he⟩

theorem Exp.det {t : SpTree} {e : Edge} {P P' : List Edge} (h : Exp t e P) (h' : Exp t e P') :
    P = P' := by
  induction h generalizing P' with
  | leaf => cases h'; rfl
  | node hf _ _ ih1 ih2 =>
    cases h' with
    | node hf' h1 h2 =>
      cases HEval.deterministic hf hf'
      rw [ih1 h1, ih2 h2]

theorem Exp.trans {t : SpTree} {e : Edge} {P : List Edge} (h : Exp t e P) :
    ∀ {P' : List Edge}, RefL P P' → ∃ t', Exp t' e P' := by
  induction h with
  | leaf e => intro P' h; exact RefL.single_inv h
  | node hf _ _ ih1 ih2 =>
    intro P' h
    obtain ⟨C1, C2, rfl, h1, h2⟩ := RefL.append_inv h
    obtain ⟨r', hr⟩ := ih1 h1
    obtain ⟨l', hl⟩ := ih2 h2
    exact ⟨_, .node hf hr hl⟩

theorem RefL.trans {A B : List Edge} (h1 : RefL A B) : ∀ {C : List Edge}, RefL B C → RefL A C := by
  induction h1 with
  | nil => intro C h; cases h; exact .nil
  | cons he _ ih =>
    intro C h
    obtain ⟨C1, C2, rfl, h1, h2⟩ := RefL.append_inv h
    obtain ⟨t', ht⟩ := he.trans h1
    exact .cons ht (ih h2)

theorem Exp.join {t : SpTree} {e : Edge} {P : List Edge} (h : Exp t e P) :
    ∀ {u : SpTree} {Q : List Edge}, Exp u e Q → ∃ C, Exp (t.join u) e C ∧ RefL P C ∧ RefL Q C := by
  induction h with
  | leaf e => intro u Q h; exact ⟨Q, h, RefL.single h, RefL.refl Q⟩
  | node hf h1 h2 ih1 ih2 =>
    intro u Q h
    cases h with
    | leaf => exact ⟨_, .node hf h1 h2, RefL.refl _, RefL.single (.node hf h1 h2)⟩
    | node hf' h1' h2' =>
      cases HEval.deterministic hf hf'
      obtain ⟨C1, e1, r1, r1'⟩ := ih1 h1'
      obtain ⟨C2, e2, r2, r2'⟩ := ih2 h2'
      exact ⟨C1 ++ C2, .node hf e1 e2, r1.append r2, r1'.append r2'⟩

theorem RefL.confluent {L A : List Edge} (h : RefL L A) :
    ∀ {B : List Edge}, RefL L B → ∃ C, RefL A C ∧ RefL B C := by
  induction h with
  | nil => intro B h; cases h; exact ⟨[], .nil, .nil⟩
  | cons he _ ih =>
    intro B h
    cases h with
    | cons he' hr' =>
      obtain ⟨C1, _, r1, r1'⟩ := he.join he'
      obtain ⟨C2, r2, r2'⟩ := ih hr'
      exact ⟨C1 ++ C2, r1.append r2, r1'.append r2'⟩

def ERel (R : STerm → STerm → Prop) (e e' : Edge) : Prop := R e.1 e'.1 ∧ R e.2 e'.2

structure Adm (R : STerm → STerm → Prop) : Prop where
  refl : ∀ a, R a a
  symm : ∀ {a b}, R a b → R b a
  trans : ∀ {a b c}, R a b → R b c → R a c
  app : ∀ {a b c d}, R a b → R c d → R (.app a c) (.app b d)
  conv : ∀ {a b}, Conv a b → R a b
  bt : ∀ {a b}, R a b → BT a b
  unary : ∀ {x a}, R (.app .s x) (.app .s a) → R x a
  fork : ∀ {f g z w x y a b}, BT f g → R z w → HEval f (.app (.app .s x) y) →
    HEval g (.app (.app .s a) b) → (R f g ↔ R y b ∧ R (.app x z) (.app a w))

theorem adm_BT : Adm BT where
  refl := BT.refl
  symm := BT.symm
  trans := BT.trans
  app := BT_app
  conv := conv_BT
  bt := id
  unary := by
    intro x a h
    obtain ⟨x', hx', hxx⟩ := BT_un h (.nullary .s)
    have := HEval.deterministic hx' (.nullary .s)
    injection this with _ e
    subst e; exact hxx
  fork := by
    intro f g z w x y a b hfg hzw hf hg
    obtain ⟨hx, hy⟩ := BT_bin' hfg hf hg
    exact ⟨fun _ => ⟨hy, BT_app hx hzw⟩, fun _ => hfg⟩

variable {R : STerm → STerm → Prop}

theorem ERel.symm (hR : Adm R) {e e' : Edge} (h : ERel R e e') : ERel R e' e :=
  ⟨hR.symm h.1, hR.symm h.2⟩

theorem ERel.trans (hR : Adm R) {e e' e'' : Edge} (h : ERel R e e') (h' : ERel R e' e'') :
    ERel R e e'' := ⟨hR.trans h.1 h'.1, hR.trans h.2 h'.2⟩

theorem mirror_exp (hR : Adm R) {t : SpTree} {e : Edge} {P : List Edge} (h : Exp t e P) :
    ∀ {e' : Edge}, ERel R e e' → ∃ Q, Exp t e' Q ∧ PW (ERel R) P Q := by
  induction h with
  | leaf e => intro e' he; exact ⟨[e'], .leaf e', .cons he .nil⟩
  | @node l r f z x y P Q hf _ _ ih1 ih2 =>
    rintro ⟨g, w⟩ ⟨hfg, hzw⟩
    obtain ⟨a, b, hg, -, -⟩ := BT_bin (hR.bt hfg) hf
    have hfork := (hR.fork (hR.bt hfg) hzw hf hg).1 hfg
    obtain ⟨Q1, e1, p1⟩ := ih1 (e' := (.app a w, .app b w)) ⟨hfork.2, hR.app hfork.1 hzw⟩
    obtain ⟨Q2, e2, p2⟩ := ih2 (e' := (b, w)) ⟨hfork.1, hzw⟩
    exact ⟨Q1 ++ Q2, .node hg e1 e2, p1.append p2⟩

theorem mirror (hR : Adm R) {A B : List Edge} (h : PW (ERel R) A B) :
    ∀ {A' : List Edge}, RefL A A' → ∃ B', RefL B B' ∧ PW (ERel R) A' B' := by
  induction h with
  | nil => intro A' h; cases h; exact ⟨[], .nil, .nil⟩
  | cons he _ ih =>
    intro A' h
    cases h with
    | cons hx hr =>
      obtain ⟨Q, hQ, pQ⟩ := mirror_exp hR hx he
      obtain ⟨B', hB', pB'⟩ := ih hr
      exact ⟨Q ++ B', .cons hQ hB', pQ.append pB'⟩

def Match (R : STerm → STerm → Prop) (L1 L2 : List Edge) : Prop :=
  ∃ A B, RefL L1 A ∧ RefL L2 B ∧ PW (ERel R) A B

theorem Match.refl (hR : Adm R) (L : List Edge) : Match R L L :=
  ⟨L, L, RefL.refl L, RefL.refl L, PW.refl (fun _ => ⟨hR.refl _, hR.refl _⟩) L⟩

theorem PW.symm' (hR : Adm R) {A B : List Edge} (h : PW (ERel R) A B) : PW (ERel R) B A :=
  h.flip.imp fun _ _ h => ERel.symm hR h

theorem Match.symm (hR : Adm R) {L1 L2 : List Edge} (h : Match R L1 L2) : Match R L2 L1 := by
  obtain ⟨A, B, h1, h2, h3⟩ := h
  exact ⟨B, A, h2, h1, h3.symm' hR⟩

theorem Match.trans (hR : Adm R) {L1 L2 L3 : List Edge} (h : Match R L1 L2) (h' : Match R L2 L3) :
    Match R L1 L3 := by
  obtain ⟨A, B, h1, h2, h3⟩ := h
  obtain ⟨B', C, h1', h2', h3'⟩ := h'
  obtain ⟨D, hBD, hB'D⟩ := h2.confluent h1'
  obtain ⟨A2, hA2, pA2⟩ := mirror hR (h3.symm' hR) hBD
  obtain ⟨C2, hC2, pC2⟩ := mirror hR h3' hB'D
  exact ⟨A2, C2, h1.trans hA2, h2'.trans hC2,
    PW.trans (E := ERel R) (fun _ _ _ h h' => ERel.trans hR h h') (pA2.symm' hR) pC2⟩

def init : STerm → List Edge
  | .s => []
  | .app f z => (f, z) :: init z

def F (R : STerm → STerm → Prop) (a b : STerm) : Prop := Match R (init a) (init b)

def CC : List Edge → STerm → Prop
  | [], t => Conv t .s
  | (f, z) :: L, t => Conv t (.app f z) ∧ CC L z

theorem CC_init : ∀ t, CC (init t) t
  | .s => .refl _
  | .app _ z => ⟨.refl _, CC_init z⟩

theorem CC_conv {L : List Edge} {t t' : STerm} (h : CC L t) (ht : Conv t' t) : CC L t' := by
  cases L with
  | nil => exact .trans ht h
  | cons e L => obtain ⟨f, z⟩ := e; exact ⟨.trans ht h.1, h.2⟩

theorem CC_exp {t : SpTree} {e : Edge} {P : List Edge} (h : Exp t e P) :
    ∀ {L : List Edge} {v : STerm}, CC (e :: L) v → CC (P ++ L) v := by
  induction h with
  | leaf e => intro L v h; exact h
  | @node l r f z x y P Q hf _ _ ih1 ih2 =>
    intro L v h
    obtain ⟨h1, h2⟩ := h
    rw [List.append_assoc]
    apply ih1
    refine ⟨?_, ih2 ⟨.refl _, h2⟩⟩
    refine .trans h1 ?_
    exact .trans (conv_appL (conv_of_reflTransGen hf.redStar)) (.step (.redex _ _ _))

theorem CC_ref {L L' : List Edge} (h : RefL L L') : ∀ {v : STerm}, CC L v → CC L' v := by
  induction h with
  | nil => exact id
  | @cons t e P L Q he _ ih =>
    intro v hv
    obtain ⟨f, z⟩ := e
    have := CC_exp he (L := Q) (v := v) ⟨hv.1, ih hv.2⟩
    exact this

theorem R_of_CC (hR : Adm R) {A B : List Edge} (h : PW (ERel R) A B) {a b : STerm}
    (ha : CC A a) (hb : CC B b) : R a b := by
  cases h with
  | nil => exact hR.conv (.trans ha (.symm hb))
  | @cons e e' A B he _ =>
    obtain ⟨f, z⟩ := e
    obtain ⟨g, w⟩ := e'
    exact hR.trans (hR.conv ha.1) (hR.trans (hR.app he.1 he.2) (hR.conv (.symm hb.1)))

theorem F_le (hR : Adm R) {a b : STerm} (h : F R a b) : R a b := by
  obtain ⟨A, B, h1, h2, h3⟩ := h
  exact R_of_CC hR h3 (CC_ref h1 (CC_init a)) (CC_ref h2 (CC_init b))

theorem F_app_of (hR : Adm R) {f g z w : STerm} (hfg : R f g) (hzw : F R z w) :
    F R (.app f z) (.app g w) := by
  obtain ⟨A, B, h1, h2, h3⟩ := hzw
  exact ⟨(f, z) :: A, (g, w) :: B, by simpa [init] using RefL.cons (.leaf _) h1,
    by simpa [init] using RefL.cons (.leaf _) h2, .cons ⟨hfg, F_le hR ⟨A, B, h1, h2, h3⟩⟩ h3⟩

theorem exp_top_le {t : SpTree} {e : Edge} {P : List Edge} (h : Exp t e P) :
    ∀ {c d : STerm} {P' : List Edge}, P = (c, d) :: P' →
      hcount (.app c d) ≤ hcount (.app e.1 e.2) := by
  induction h with
  | leaf e => intro c d P' h; cases h; exact le_rfl
  | @node l r f z x y P Q hf h1 _ ih1 _ =>
    intro c d P' h
    obtain ⟨p, P2, rfl⟩ := List.exists_cons_of_ne_nil h1.ne_nil
    cases h
    have := ih1 (P' := P2) rfl
    have hj := hcount_rj (t := .app f z) ⟨f, z, x, y, rfl, hf, rfl⟩
    simp only at this ⊢
    omega

theorem exp_top_lt {l r : SpTree} {e : Edge} {P : List Edge} (h : Exp (.node l r) e P)
    {c d : STerm} {P' : List Edge} (hP : P = (c, d) :: P') :
    hcount (.app c d) < hcount (.app e.1 e.2) := by
  cases h with
  | @node _ _ f z x y P Q hf h1 _ =>
    obtain ⟨p, P2, rfl⟩ := List.exists_cons_of_ne_nil h1.ne_nil
    cases hP
    have := exp_top_le h1 (P' := P2) rfl
    have hj := hcount_rj (t := .app f z) ⟨f, z, x, y, rfl, hf, rfl⟩
    simp only at this ⊢
    omega

theorem no_one_sided (hR : Adm R) {l r : SpTree} {e e' : Edge} {P X Y : List Edge}
    (h : Exp (.node l r) e P) (h1 : BT e.1 e'.1) (h2 : BT e.2 e'.2)
    (hm : PW (ERel R) (P ++ X) (e' :: Y)) : False := by
  obtain ⟨⟨c, d⟩, P2, rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil
  have hlt := exp_top_lt h rfl
  cases hm with
  | cons he _ =>
    have e1 := hcount_BT (hR.bt he.1) (hR.bt he.2)
    have e2 := hcount_BT h1 h2
    simp only at e1 e2 hlt
    omega

theorem align_top (hR : Adm R) {t : SpTree} {e : Edge} {P : List Edge} (h : Exp t e P) :
    ∀ {u : SpTree} {e' : Edge} {Q X Y : List Edge}, Exp u e' Q → BT e.1 e'.1 → BT e.2 e'.2 →
      PW (ERel R) (P ++ X) (Q ++ Y) → P.length = Q.length ∧ ERel R e e' := by
  induction h with
  | leaf e =>
    intro u e' Q X Y hQ h1 h2 hm
    cases hQ with
    | leaf => cases hm with | cons he _ => exact ⟨rfl, he⟩
    | node hg hq1 hq2 =>
      exact (no_one_sided hR (.node hg hq1 hq2) h1.symm h2.symm (hm.symm' hR)).elim
  | @node l r f z x y P Q hf hP1 hP2 ih1 ih2 =>
    intro u e' Q' X Y hQ h1 h2 hm
    cases hQ with
    | leaf => exact (no_one_sided hR (.node hf hP1 hP2) h1 h2 hm).elim
    | @node l' r' g w a b P' Q'' hg hq1 hq2 =>
      obtain ⟨hxa, hyb⟩ := BT_bin' h1 hf hg
      rw [List.append_assoc, List.append_assoc] at hm
      obtain ⟨hl1, hr1⟩ := ih1 hq1 (BT_app hxa h2) (BT_app hyb h2) hm
      obtain ⟨-, hm2⟩ := PW.split hl1 hm
      obtain ⟨hl2, hr2⟩ := ih2 hq2 hyb h2 hm2
      refine ⟨by simp [hl1, hl2], ?_, hr2.2⟩
      exact (hR.fork h1 hr2.2 hf hg).2 ⟨hr2.1, hr1.1⟩

theorem F_refl (hR : Adm R) (a : STerm) : F R a a := Match.refl hR _

theorem F_symm (hR : Adm R) {a b : STerm} (h : F R a b) : F R b a := Match.symm hR h

theorem F_trans (hR : Adm R) {a b c : STerm} (h : F R a b) (h' : F R b c) : F R a c :=
  Match.trans hR h h'

theorem F_app (hR : Adm R) {a b c d : STerm} (h1 : F R a b) (h2 : F R c d) :
    F R (.app a c) (.app b d) :=
  F_trans hR (F_app_of hR (F_le hR h1) (F_refl hR c)) (F_app_of hR (hR.refl b) h2)

theorem F_redex (hR : Adm R) (x y z : STerm) :
    F R (.app (.app (.app .s x) y) z) (.app (.app x z) (.app y z)) := by
  refine ⟨_, init (.app (.app x z) (.app y z)), ?_, RefL.refl _, PW.refl (fun _ => ⟨hR.refl _, hR.refl _⟩) _⟩
  have := RefL.cons (L := init z) (.node (heval_lit x y) (.leaf (.app x z, .app y z)) (.leaf (y, z)))
    (RefL.refl _)
  simpa [init] using this

theorem F_conv (hR : Adm R) {a b : STerm} (h : Conv a b) : F R a b := by
  induction h with
  | step r =>
    induction r with
    | redex x y z => exact F_redex hR x y z
    | appL _ ih => exact F_app hR ih (F_refl hR _)
    | appR _ ih => exact F_app hR (F_refl hR _) ih
  | refl a => exact F_refl hR a
  | symm _ ih => exact F_symm hR ih
  | trans _ _ ih1 ih2 => exact F_trans hR ih1 ih2

theorem F_factor (hR : Adm R) {f g z w : STerm} (hfg : BT f g) (hzw : BT z w) :
    F R (.app f z) (.app g w) ↔ R f g ∧ F R z w := by
  constructor
  · rintro ⟨A, B, h1, h2, h3⟩
    cases h1 with
    | @cons t _ P _ A' he hA =>
      cases h2 with
      | @cons u _ Q _ B' hg hB =>
        obtain ⟨hl, hr⟩ := align_top hR he hg hfg hzw h3
        exact ⟨hr.1, A', B', hA, hB, (PW.split hl h3).2⟩
  · rintro ⟨h1, h2⟩
    exact F_app_of hR h1 h2

theorem F_bt (hR : Adm R) {a b : STerm} (h : F R a b) : BT a b := hR.bt (F_le hR h)

theorem F_unary (hR : Adm R) {x a : STerm} (h : F R (.app .s x) (.app .s a)) : F R x a :=
  ((F_factor hR (BT.refl _) (adm_BT.unary (F_bt hR h))).1 h).2

theorem F_fork (hR : Adm R) {f g z w x y a b : STerm} (hfg : BT f g) (hzw : F R z w)
    (hf : HEval f (.app (.app .s x) y)) (hg : HEval g (.app (.app .s a) b)) :
    (F R f g ↔ F R y b ∧ F R (.app x z) (.app a w)) := by
  obtain ⟨hxa, hyb⟩ := BT_bin' hfg hf hg
  have cf : F R f (.app (.app .s x) y) := F_conv hR (conv_of_reflTransGen hf.redStar)
  have cg : F R g (.app (.app .s a) b) := F_conv hR (conv_of_reflTransGen hg.redStar)
  have hSx : BT (.app .s x) (.app .s a) := BT_app (BT.refl _) hxa
  have e1 : F R f g ↔ F R (.app (.app .s x) y) (.app (.app .s a) b) :=
    ⟨fun h => F_trans hR (F_symm hR cf) (F_trans hR h cg),
     fun h => F_trans hR cf (F_trans hR h (F_symm hR cg))⟩
  have e2 := F_factor hR hSx hyb
  have e3 : R (.app .s x) (.app .s a) ↔ R x a :=
    ⟨hR.unary, fun h => hR.app (hR.refl _) h⟩
  have e4 := F_factor hR hxa (F_bt hR hzw)
  rw [e1, e2, e3, e4]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1, hzw⟩, fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩⟩

theorem F_adm (hR : Adm R) : Adm (F R) where
  refl := F_refl hR
  symm := F_symm hR
  trans := F_trans hR
  app := F_app hR
  conv := F_conv hR
  bt := F_bt hR
  unary := F_unary hR
  fork := fun hfg hzw hf hg => F_fork hR hfg hzw hf hg

def Lev : ℕ → STerm → STerm → Prop
  | 0 => BT
  | n + 1 => F (Lev n)

theorem lev_adm : ∀ n, Adm (Lev n)
  | 0 => adm_BT
  | n + 1 => F_adm (lev_adm n)

theorem lev_succ_le (n : ℕ) {a b : STerm} (h : Lev (n + 1) a b) : Lev n a b := F_le (lev_adm n) h

theorem conv_lev (n : ℕ) {a b : STerm} (h : Conv a b) : Lev n a b := (lev_adm n).conv h

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem

variable {R : STerm → STerm → Prop}

theorem RayN.rayFin_iff : ∀ {k : ℕ} {f c : STerm}, RayN k f c → (RayFin f ↔ RayFin c)
  | 0, _, _, h => by simp only [RayN] at h; subst h; rfl
  | _ + 1, _, _, ⟨_, h1, h2⟩ => (clock_step h1).1.trans h2.rayFin_iff

theorem exp_bot {t : SpTree} {e : Edge} {P : List Edge} (h : Exp t e P) :
    ∃ k c P', P = P' ++ [(c, e.2)] ∧ RayN k e.1 c ∧ (∀ l r, t = .node l r → 0 < k) := by
  induction h with
  | leaf e => exact ⟨0, e.1, [], rfl, rfl, fun _ _ h => by cases h⟩
  | @node l r f z x y P Q hf _ _ _ ih2 =>
    obtain ⟨k, c, P', rfl, hk, -⟩ := ih2
    exact ⟨k + 1, c, P ++ P', by simp, ⟨y, ⟨x, hf⟩, hk⟩, fun _ _ _ => Nat.succ_pos k⟩

theorem PW.last {E : Edge → Edge → Prop} {A B : List Edge} {a b : Edge}
    (h : PW E (A ++ [a]) (B ++ [b])) : E a b := by
  have hl := h.length
  simp at hl
  exact (PW.split hl h).2 |> fun h => by cases h with | cons h _ => exact h

theorem PW.split_end {E : Edge → Edge → Prop} {A B C D : List Edge} (hl : C.length = D.length)
    (h : PW E (A ++ C) (B ++ D)) : PW E A B ∧ PW E C D := by
  have := h.length
  simp at this
  exact PW.split (by omega) h

theorem no_one_sided_bot (hR : Adm R) {l r : SpTree} {e e' : Edge} {P X Y : List Edge}
    (h : Exp (.node l r) e P) (h1 : BT e.1 e'.1)
    (hm : PW (ERel R) (X ++ P) (Y ++ [e'])) : False := by
  obtain ⟨k, c, P', rfl, hk, hpos⟩ := exp_bot h
  have hk0 := hpos l r rfl
  rw [← List.append_assoc] at hm
  have he := hm.last
  have h2 := (clock_BT (hR.bt he.1)).2
  have h3 := (clock_BT h1).2
  have h4 := clock_rayN hk
  simp only at h2 h3 h4
  omega

theorem align_bot (hR : Adm R) {t : SpTree} {e : Edge} {P : List Edge} (h : Exp t e P) :
    ∀ {u : SpTree} {e' : Edge} {Q X Y : List Edge}, Exp u e' Q → BT e.1 e'.1 → BT e.2 e'.2 →
      PW (ERel R) (X ++ P) (Y ++ Q) → P.length = Q.length ∧ ERel R e e' := by
  induction h with
  | leaf e =>
    intro u e' Q X Y hQ h1 h2 hm
    cases hQ with
    | leaf => exact ⟨rfl, hm.last⟩
    | node hg hq1 hq2 =>
      exact (no_one_sided_bot hR (.node hg hq1 hq2) h1.symm (hm.symm' hR)).elim
  | @node l r f z x y P Q hf hP1 hP2 ih1 ih2 =>
    intro u e' Q' X Y hQ h1 h2 hm
    cases hQ with
    | leaf => exact (no_one_sided_bot hR (.node hf hP1 hP2) h1 hm).elim
    | @node l' r' g w a b P' Q'' hg hq1 hq2 =>
      obtain ⟨hxa, hyb⟩ := BT_bin' h1 hf hg
      rw [← List.append_assoc, ← List.append_assoc] at hm
      obtain ⟨hl2, hr2⟩ := ih2 hq2 hyb h2 hm
      obtain ⟨hm1, -⟩ := PW.split_end hl2 hm
      obtain ⟨hl1, hr1⟩ := ih1 hq1 (BT_app hxa h2) (BT_app hyb h2) hm1
      refine ⟨by simp [hl1, hl2], ?_, hr2.2⟩
      exact (hR.fork h1 hr2.2 hf hg).2 ⟨hr2.1, hr1.1⟩

inductive RowR : List Edge → List Edge → Option (List (STerm × STerm)) → Prop
  | nil : RowR [] [] (some [])
  | nilL {e : Edge} {L : List Edge} : RowR [] (e :: L) none
  | nilR {e : Edge} {L : List Edge} : RowR (e :: L) [] none
  | type {f z g w : STerm} {L1 L2 : List Edge} : ¬ (RayFin f ↔ RayFin g) →
      RowR ((f, z) :: L1) ((g, w) :: L2) none
  | bad {f z g w : STerm} {L1 L2 : List Edge} : (RayFin f ↔ RayFin g) → BT f g → ¬ BT z w →
      RowR ((f, z) :: L1) ((g, w) :: L2) none
  | ok {f z g w : STerm} {L1 L2 : List Edge} {res : Option (List (STerm × STerm))} :
      (RayFin f ↔ RayFin g) → BT f g → BT z w → RowR L1 L2 res →
      RowR ((f, z) :: L1) ((g, w) :: L2) (res.map ((f, g) :: ·))
  | splitL {f z g w x y : STerm} {L1 L2 : List Edge} {res : Option (List (STerm × STerm))} :
      (RayFin f ↔ RayFin g) → ¬ BT f g → clock g ≤ clock f → HEval f (.app (.app .s x) y) →
      RowR ((y, z) :: (.app x z, .app y z) :: L1) ((g, w) :: L2) res →
      RowR ((f, z) :: L1) ((g, w) :: L2) res
  | stuckL {f z g w : STerm} {L1 L2 : List Edge} :
      (RayFin f ↔ RayFin g) → ¬ BT f g → clock g ≤ clock f → (∀ x y, ¬ HEval f (.app (.app .s x) y)) →
      RowR ((f, z) :: L1) ((g, w) :: L2) none
  | splitR {f z g w a b : STerm} {L1 L2 : List Edge} {res : Option (List (STerm × STerm))} :
      (RayFin f ↔ RayFin g) → ¬ BT f g → clock f < clock g → HEval g (.app (.app .s a) b) →
      RowR ((f, z) :: L1) ((b, w) :: (.app a w, .app b w) :: L2) res →
      RowR ((f, z) :: L1) ((g, w) :: L2) res
  | stuckR {f z g w : STerm} {L1 L2 : List Edge} :
      (RayFin f ↔ RayFin g) → ¬ BT f g → clock f < clock g → (∀ a b, ¬ HEval g (.app (.app .s a) b)) →
      RowR ((f, z) :: L1) ((g, w) :: L2) none

def AllR (R : STerm → STerm → Prop) (res : Option (List (STerm × STerm))) : Prop :=
  ∃ ps, res = some ps ∧ ∀ p ∈ ps, R p.1 p.2

def MatchB (R : STerm → STerm → Prop) (B1 B2 : List Edge) : Prop :=
  Match R B1.reverse B2.reverse

theorem refL_snoc_inv {A C : List Edge} {e : Edge} (h : RefL (A ++ [e]) C) :
    ∃ C1 C2 t, C = C1 ++ C2 ∧ RefL A C1 ∧ Exp t e C2 := by
  obtain ⟨C1, C2, rfl, h1, h2⟩ := RefL.append_inv h
  obtain ⟨t, ht⟩ := RefL.single_inv h2
  exact ⟨C1, C2, t, rfl, h1, ht⟩

theorem refL_snoc {A C1 C2 : List Edge} {e : Edge} {t : SpTree} (h1 : RefL A C1) (h2 : Exp t e C2) :
    RefL (A ++ [e]) (C1 ++ C2) := h1.append (RefL.single h2)

theorem refL_split {A : List Edge} {f z x y : STerm} (hf : HEval f (.app (.app .s x) y)) :
    RefL (A ++ [(f, z)]) (A ++ [(.app x z, .app y z), (y, z)]) :=
  refL_snoc (RefL.refl A) (.node hf (.leaf _) (.leaf _))

theorem forced_split (hR : Adm R) {C1 C2 D1 D2 : List Edge} {f z g w : STerm} {t u : SpTree}
    (hfg : ¬ BT f g) (hc : clock g ≤ clock f) (ht : Exp t (f, z) C2) (hu : Exp u (g, w) D2)
    (hm : PW (ERel R) (C1 ++ C2) (D1 ++ D2)) : ∃ l r, t = .node l r := by
  cases ht with
  | node _ _ _ => exact ⟨_, _, rfl⟩
  | leaf =>
    exfalso
    obtain ⟨k, c, P', rfl, hk, -⟩ := exp_bot hu
    rw [← List.append_assoc] at hm
    have hl := hm.last
    exact not_BT_ray_of_clock hfg hc hk (hR.bt hl.1)

theorem row_sound (hR : Adm R) {B1 B2 : List Edge} {res : Option (List (STerm × STerm))}
    (h : RowR B1 B2 res) : MatchB R B1 B2 → AllR R res := by
  induction h with
  | nil => intro; exact ⟨[], rfl, by simp⟩
  | @nilL e L =>
    rintro ⟨A, B, h1, h2, h3⟩
    cases h1
    simp only [List.reverse_cons] at h2
    obtain ⟨C1, C2, t, rfl, -, ht⟩ := refL_snoc_inv h2
    have hl := h3.length
    simp only [List.length_append, List.length_nil] at hl
    exact (ht.ne_nil (List.eq_nil_of_length_eq_zero (by omega))).elim
  | @nilR e L =>
    rintro ⟨A, B, h1, h2, h3⟩
    cases h2
    simp only [List.reverse_cons] at h1
    obtain ⟨C1, C2, t, rfl, -, ht⟩ := refL_snoc_inv h1
    have hl := h3.length
    simp only [List.length_append, List.length_nil] at hl
    exact (ht.ne_nil (List.eq_nil_of_length_eq_zero (by omega))).elim
  | @type f z g w L1 L2 hty =>
    rintro ⟨A, B, h1, h2, h3⟩
    simp only [List.reverse_cons] at h1 h2
    obtain ⟨C1, C2, t, rfl, -, ht⟩ := refL_snoc_inv h1
    obtain ⟨D1, D2, u, rfl, -, hu⟩ := refL_snoc_inv h2
    obtain ⟨k, c, P', rfl, hk, -⟩ := exp_bot ht
    obtain ⟨l, d, Q', rfl, hl, -⟩ := exp_bot hu
    simp only [← List.append_assoc] at h3
    have := (clock_BT (hR.bt h3.last.1)).1
    exact (hty (hk.rayFin_iff.trans (this.trans hl.rayFin_iff.symm))).elim
  | @bad f z g w L1 L2 _ hfg hzw =>
    rintro ⟨A, B, h1, h2, h3⟩
    simp only [List.reverse_cons] at h1 h2
    obtain ⟨C1, C2, t, rfl, -, ht⟩ := refL_snoc_inv h1
    obtain ⟨D1, D2, u, rfl, -, hu⟩ := refL_snoc_inv h2
    exact (hzw (hR.bt (align_bot hR ht hu hfg (by
      obtain ⟨k, c, P', rfl, -, -⟩ := exp_bot ht
      obtain ⟨l, d, Q', rfl, -, -⟩ := exp_bot hu
      simp only [← List.append_assoc] at h3
      exact hR.bt h3.last.2) h3).2.2)).elim
  | @ok f z g w L1 L2 res _ hfg hzw _ ih =>
    rintro ⟨A, B, h1, h2, h3⟩
    simp only [List.reverse_cons] at h1 h2
    obtain ⟨C1, C2, t, rfl, hC1, ht⟩ := refL_snoc_inv h1
    obtain ⟨D1, D2, u, rfl, hD1, hu⟩ := refL_snoc_inv h2
    obtain ⟨hl, he⟩ := align_bot hR ht hu hfg hzw h3
    obtain ⟨ps, rfl, hps⟩ := ih ⟨C1, D1, hC1, hD1, (PW.split_end hl h3).1⟩
    refine ⟨(f, g) :: ps, rfl, ?_⟩
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact he.1
    · exact hps p hp
  | @splitL f z g w x y L1 L2 res _ hfg hc hf _ ih =>
    rintro ⟨A, B, h1, h2, h3⟩
    simp only [List.reverse_cons] at h1 h2
    obtain ⟨C1, C2, t, rfl, hC1, ht⟩ := refL_snoc_inv h1
    obtain ⟨D1, D2, u, rfl, hD1, hu⟩ := refL_snoc_inv h2
    obtain ⟨l, r, rfl⟩ := forced_split hR hfg hc ht hu h3
    cases ht with
    | @node _ _ _ _ _ _ P Q hf' hr hl =>
      cases HEval.deterministic hf hf'
      have hh : RefL [(.app x z, .app y z), (y, z)] (P ++ Q) := by
        simpa using RefL.cons hr (RefL.cons hl RefL.nil)
      refine ih ⟨C1 ++ (P ++ Q), D1 ++ D2, ?_, ?_, h3⟩
      · simpa [List.append_assoc] using hC1.append hh
      · simpa using refL_snoc hD1 hu
  | @stuckL f z g w L1 L2 _ hfg hc hf =>
    rintro ⟨A, B, h1, h2, h3⟩
    simp only [List.reverse_cons] at h1 h2
    obtain ⟨C1, C2, t, rfl, hC1, ht⟩ := refL_snoc_inv h1
    obtain ⟨D1, D2, u, rfl, hD1, hu⟩ := refL_snoc_inv h2
    obtain ⟨l, r, rfl⟩ := forced_split hR hfg hc ht hu h3
    cases ht with
    | node hf' _ _ => exact (hf _ _ hf').elim
  | @splitR f z g w a b L1 L2 res _ hfg hc hg _ ih =>
    rintro ⟨A, B, h1, h2, h3⟩
    simp only [List.reverse_cons] at h1 h2
    obtain ⟨C1, C2, t, rfl, hC1, ht⟩ := refL_snoc_inv h1
    obtain ⟨D1, D2, u, rfl, hD1, hu⟩ := refL_snoc_inv h2
    obtain ⟨l, r, rfl⟩ := forced_split hR (fun h => hfg h.symm) hc.le hu ht (h3.symm' hR)
    cases hu with
    | @node _ _ _ _ _ _ P Q hg' hr hl =>
      cases HEval.deterministic hg hg'
      have hh : RefL [(.app a w, .app b w), (b, w)] (P ++ Q) := by
        simpa using RefL.cons hr (RefL.cons hl RefL.nil)
      refine ih ⟨C1 ++ C2, D1 ++ (P ++ Q), ?_, ?_, h3⟩
      · simpa using refL_snoc hC1 ht
      · simpa [List.append_assoc] using hD1.append hh
  | @stuckR f z g w L1 L2 _ hfg hc hg =>
    rintro ⟨A, B, h1, h2, h3⟩
    simp only [List.reverse_cons] at h1 h2
    obtain ⟨C1, C2, t, rfl, hC1, ht⟩ := refL_snoc_inv h1
    obtain ⟨D1, D2, u, rfl, hD1, hu⟩ := refL_snoc_inv h2
    obtain ⟨l, r, rfl⟩ := forced_split hR (fun h => hfg h.symm) hc.le hu ht (h3.symm' hR)
    cases hu with
    | node hg' _ _ => exact (hg _ _ hg').elim

def CB : List Edge → Prop
  | [] => True
  | [_] => True
  | e :: e' :: L => Conv e'.2 (.app e.1 e.2) ∧ CB (e' :: L)

def BotR (R : STerm → STerm → Prop) : List Edge → List Edge → Prop
  | e :: _, e' :: _ => R e.2 e'.2
  | _, _ => True

theorem CB_tail {e : Edge} {L : List Edge} (h : CB (e :: L)) : CB L := by
  cases L with
  | nil => trivial
  | cons e' L => exact h.2

theorem CB_split {f z x y : STerm} {L : List Edge} (hf : HEval f (.app (.app .s x) y))
    (h : CB ((f, z) :: L)) : CB ((y, z) :: (.app x z, .app y z) :: L) := by
  refine ⟨.refl _, ?_⟩
  cases L with
  | nil => trivial
  | cons e' L =>
    refine ⟨.trans h.1 ?_, h.2⟩
    exact .trans (conv_appL (conv_of_reflTransGen hf.redStar)) (.step (.redex _ _ _))

theorem row_complete (hR : Adm R) {B1 B2 : List Edge} {res : Option (List (STerm × STerm))}
    (h : RowR B1 B2 res) : CB B1 → CB B2 → BotR R B1 B2 → AllR R res → MatchB R B1 B2 := by
  induction h with
  | nil => intros; exact Match.refl hR []
  | nilL => rintro - - - ⟨ps, h, -⟩; cases h
  | nilR => rintro - - - ⟨ps, h, -⟩; cases h
  | type => rintro - - - ⟨ps, h, -⟩; cases h
  | bad => rintro - - - ⟨ps, h, -⟩; cases h
  | stuckL => rintro - - - ⟨ps, h, -⟩; cases h
  | stuckR => rintro - - - ⟨ps, h, -⟩; cases h
  | @ok f z g w L1 L2 res _ _ _ _ ih =>
    intro c1 c2 hb ⟨ps, hps, hall⟩
    cases res with
    | none => cases hps
    | some qs =>
      simp only [Option.map_some, Option.some.injEq] at hps
      subst hps
      have hfg : R f g := hall (f, g) (by simp)
      have hzw : R z w := hb
      have hb' : BotR R L1 L2 := by
        cases L1 with
        | nil => trivial
        | cons e1 L1 =>
          cases L2 with
          | nil => trivial
          | cons e2 L2 =>
            exact hR.trans (hR.conv c1.1) (hR.trans (hR.app hfg hzw) (hR.conv (.symm c2.1)))
      obtain ⟨A, B, h1, h2, h3⟩ :=
        ih (CB_tail c1) (CB_tail c2) hb' ⟨qs, rfl, fun p hp => hall p (by simp [hp])⟩
      refine ⟨A ++ [(f, z)], B ++ [(g, w)], ?_, ?_, h3.append (.cons ⟨hfg, hzw⟩ .nil)⟩
      · simpa using refL_snoc h1 (.leaf (f, z))
      · simpa using refL_snoc h2 (.leaf (g, w))
  | @splitL f z g w x y L1 L2 res _ _ _ hf _ ih =>
    intro c1 c2 hb hres
    obtain ⟨A, B, h1, h2, h3⟩ := ih (CB_split hf c1) c2 hb hres
    refine ⟨A, B, ?_, h2, h3⟩
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h1 ⊢
    exact (refL_split hf).trans (by simpa using h1)
  | @splitR f z g w a b L1 L2 res _ _ _ hg _ ih =>
    intro c1 c2 hb hres
    obtain ⟨A, B, h1, h2, h3⟩ := ih c1 (CB_split hg c2) hb hres
    refine ⟨A, B, h1, ?_, h3⟩
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h2 ⊢
    exact (refL_split hg).trans (by simpa using h2)

theorem row_tests (hR : Adm R) {B1 B2 : List Edge} {res : Option (List (STerm × STerm))}
    (h : RowR B1 B2 res) (c1 : CB B1) (c2 : CB B2) (hb : BotR R B1 B2) :
    MatchB R B1 B2 ↔ AllR R res :=
  ⟨row_sound hR h, row_complete hR h c1 c2 hb⟩

def initB (t : STerm) : List Edge := (init t).reverse

theorem CB_append_init : ∀ (t : STerm) (L : List Edge), CB L →
    (∀ e ∈ L.head?, Conv e.2 t) → CB ((init t).reverse ++ L)
  | .s, L, h, _ => by simpa [init] using h
  | .app f z, L, h, hh => by
    simp only [init, List.reverse_cons, List.append_assoc, List.singleton_append]
    apply CB_append_init z
    · cases L with
      | nil => trivial
      | cons e L => exact ⟨hh e rfl, h⟩
    · intro e he; simp at he; subst he; exact .refl _

theorem CB_initB (t : STerm) : CB (initB t) := by
  simpa [initB] using CB_append_init t [] trivial (by simp)

theorem BotR_initB (hR : Adm R) (a b : STerm) : BotR R (initB a) (initB b) := by
  have key : ∀ t : STerm, initB t = [] ∨ ∃ f L, initB t = (f, .s) :: L := by
    intro t
    induction t with
    | s => exact Or.inl rfl
    | app f z _ ihz =>
      right
      rcases ihz with h | ⟨g, L, h⟩
      · refine ⟨f, [], ?_⟩
        simp only [initB, init, List.reverse_cons] at h ⊢
        rw [h]
        cases z with
        | s => rfl
        | app _ _ => simp [init] at h
      · refine ⟨g, L ++ [(f, z)], ?_⟩
        simp only [initB, init, List.reverse_cons] at h ⊢
        rw [h]; rfl
  rcases key a with ha | ⟨f, L, ha⟩ <;> rcases key b with hb | ⟨g, M, hb⟩ <;>
    simp only [ha, hb, BotR]
  exact hR.refl _

theorem lev_succ_iff_row (n : ℕ) {a b : STerm} {res : Option (List (STerm × STerm))}
    (h : RowR (initB a) (initB b) res) : Lev (n + 1) a b ↔ AllR (Lev n) res := by
  have := row_tests (lev_adm n) h (CB_initB a) (CB_initB b) (BotR_initB (lev_adm n) a b)
  simpa [MatchB, initB, Lev, F] using this

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem

def Halts (B1 B2 : List Edge) : Prop := ∃ res, RowR B1 B2 res

inductive SR (z : STerm) : STerm × List Edge → STerm × List Edge → Prop
  | refl (p : STerm × List Edge) : SR z p p
  | step {f x y : STerm} {L : List Edge} {q : STerm × List Edge} :
      HEval f (.app (.app .s x) y) → SR z (y, (.app x z, .app y z) :: L) q → SR z (f, L) q

theorem rayN_zero (u : STerm) : RayN 0 u u := rfl

theorem zstep_reach_zero (m n : ℕ) : zstep^[m] (m, n) = (0, n) := by
  rw [iter_pos m m n le_rfl, Nat.sub_self]

theorem Z_reach (m n : ℕ) : ∀ J, n ≤ J → ∃ d, RayN d (Z m n) (Z 0 J) := by
  intro J hJ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hJ
  induction k with
  | zero =>
    refine ⟨m, ?_⟩
    have := rayN_Zs m (m, n)
    rwa [zstep_reach_zero] at this
  | succ k ih =>
    obtain ⟨d, hd⟩ := ih (by omega)
    refine ⟨d + (n + k + 1), RayN.add hd ?_⟩
    have := rayN_Zs (n + k + 1) (0, n + k)
    rw [Function.iterate_succ_apply] at this
    simp only [zstep] at this
    rw [zstep_reach_zero] at this
    exact this

theorem bottom_phase_aux (z w : STerm) : ∀ (n : ℕ) (f g u u' : STerm) (d e : ℕ) (L1 L2 : List Edge),
    d + e = n → RayN d f u → RayN e g u' → clock u = clock u' →
    (u = u' ∨ ((¬ ∃ y, RayStep y u) ∧ ¬ ∃ y, RayStep y u')) →
    (∀ f' L1' g' L2', SR z (f, L1) (f', L1') → SR w (g, L2) (g', L2') → BT f' g' → BT z w →
      Halts L1' L2') →
    Halts ((f, z) :: L1) ((g, w) :: L2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f g u u' d e L1 L2 hn hd he hc hterm hT
  by_cases hty : RayFin f ↔ RayFin g
  swap
  · exact ⟨_, .type hty⟩
  by_cases hfg : BT f g
  · by_cases hzw : BT z w
    · obtain ⟨res, hres⟩ := hT f L1 g L2 (.refl _) (.refl _) hfg hzw
      exact ⟨_, .ok hty hfg hzw hres⟩
    · exact ⟨_, .bad hty hfg hzw⟩
  have cf := clock_rayN hd
  have cg := clock_rayN he
  by_cases hle : clock g ≤ clock f
  ·
    cases d with
    | zero =>
      simp only [RayN] at hd
      subst hd
      cases e with
      | zero =>
        simp only [RayN] at he
        subst he
        rcases hterm with rfl | ⟨hu, -⟩
        · exact absurd (BT.refl _) hfg
        · exact ⟨_, .stuckL hty hfg hle fun x y h => hu ⟨y, x, h⟩⟩
      | succ e => push_cast at cf cg; omega
    | succ d =>
      obtain ⟨y, ⟨x, hx⟩, hd'⟩ := hd
      obtain ⟨res, hres⟩ := ih (d + e) (by omega) y g u u' d e ((.app x z, .app y z) :: L1) L2 rfl
        hd' he hc hterm (fun f' L1' g' L2' h1 h2 => hT f' L1' g' L2' (.step hx h1) h2)
      exact ⟨_, .splitL hty hfg hle hx hres⟩
  · push Not at hle
    cases e with
    | zero =>
      push_cast at cf cg; omega
    | succ e =>
      obtain ⟨y, ⟨x, hx⟩, he'⟩ := he
      obtain ⟨res, hres⟩ := ih (d + e) (by omega) f y u u' d e L1 ((.app x w, .app y w) :: L2) rfl
        hd he' hc hterm (fun f' L1' g' L2' h1 h2 => hT f' L1' g' L2' h1 (.step hx h2))
      exact ⟨_, .splitR hty hfg hle hx hres⟩

theorem bottom_phase {f g z w : STerm} {L1 L2 : List Edge}
    (hT : ∀ f' L1' g' L2', SR z (f, L1) (f', L1') → SR w (g, L2) (g', L2') → BT f' g' → BT z w →
      Halts L1' L2') :
    Halts ((f, z) :: L1) ((g, w) :: L2) := by
  by_cases hty : RayFin f ↔ RayFin g
  swap
  · exact ⟨_, .type hty⟩
  rcases rayFin_or_rayZ f with ⟨d, u, hd, hu⟩ | ⟨k, ⟨m, n⟩, hk⟩
  · obtain ⟨e, u', he, hu'⟩ := hty.1 ⟨d, u, hd, hu⟩
    have c1 := clock_fin (rayN_zero u) hu
    have c2 := clock_fin (rayN_zero u') hu'
    exact bottom_phase_aux z w _ f g u u' d e L1 L2 rfl hd he (by rw [c1, c2])
      (Or.inr ⟨hu, hu'⟩) hT
  · rcases rayFin_or_rayZ g with hg | ⟨k', ⟨m', n'⟩, hk'⟩
    · exact absurd (hty.2 hg) (not_rayFin_of_rayZ ⟨k, _, hk⟩)
    obtain ⟨d1, h1⟩ := Z_reach m n (max n n') (le_max_left _ _)
    obtain ⟨d2, h2⟩ := Z_reach m' n' (max n n') (le_max_right _ _)
    exact bottom_phase_aux z w _ f g _ _ (k + d1) (k' + d2) L1 L2 rfl (RayN.add hk h1)
      (RayN.add hk' h2) rfl (Or.inl rfl) hT

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

abbrev S2 := List Edge × List Edge

inductive NStep : S2 → S2 → Prop
  | ok {f z g w : STerm} {L1 L2 : List Edge} : (RayFin f ↔ RayFin g) → BT f g → BT z w →
      NStep ((f, z) :: L1, (g, w) :: L2) (L1, L2)
  | splitL {f z g w x y : STerm} {L1 L2 : List Edge} : (RayFin f ↔ RayFin g) → ¬ BT f g →
      clock g ≤ clock f → HEval f (.app (.app .s x) y) →
      NStep ((f, z) :: L1, (g, w) :: L2) ((y, z) :: (.app x z, .app y z) :: L1, (g, w) :: L2)
  | splitR {f z g w a b : STerm} {L1 L2 : List Edge} : (RayFin f ↔ RayFin g) → ¬ BT f g →
      clock f ≤ clock g → HEval g (.app (.app .s a) b) →
      NStep ((f, z) :: L1, (g, w) :: L2) ((f, z) :: L1, (b, w) :: (.app a w, .app b w) :: L2)

def WF (s : S2) : Prop := Acc (fun t u => NStep u t) s

theorem halts_of_WF {s : S2} (h : WF s) : Halts s.1 s.2 := by
  induction h with
  | intro s _ ih =>
  obtain ⟨B1, B2⟩ := s
  cases B1 with
  | nil =>
    cases B2 with
    | nil => exact ⟨_, .nil⟩
    | cons e L => exact ⟨_, .nilL⟩
  | cons e1 L1 =>
    cases B2 with
    | nil => exact ⟨_, .nilR⟩
    | cons e2 L2 =>
      obtain ⟨f, z⟩ := e1
      obtain ⟨g, w⟩ := e2
      by_cases hty : RayFin f ↔ RayFin g
      swap
      · exact ⟨_, .type hty⟩
      by_cases hfg : BT f g
      · by_cases hzw : BT z w
        · obtain ⟨res, h⟩ := ih _ (NStep.ok hty hfg hzw)
          exact ⟨_, .ok hty hfg hzw h⟩
        · exact ⟨_, .bad hty hfg hzw⟩
      · by_cases hc : clock g ≤ clock f
        · by_cases hb : ∃ x y, HEval f (.app (.app .s x) y)
          · obtain ⟨x, y, hxy⟩ := hb
            obtain ⟨res, h⟩ := ih _ (NStep.splitL (z := z) (w := w) (L1 := L1) (L2 := L2) hty hfg hc hxy)
            exact ⟨_, .splitL hty hfg hc hxy h⟩
          · simp only [not_exists] at hb
            exact ⟨_, .stuckL hty hfg hc hb⟩
        · have hc' : clock f < clock g := lt_of_not_ge hc
          by_cases hb : ∃ a b, HEval g (.app (.app .s a) b)
          · obtain ⟨a, b, hab⟩ := hb
            obtain ⟨res, h⟩ :=
              ih _ (NStep.splitR (z := z) (w := w) (L1 := L1) (L2 := L2) hty hfg hc'.le hab)
            exact ⟨_, .splitR hty hfg hc' hab h⟩
          · simp only [not_exists] at hb
            exact ⟨_, .stuckR hty hfg hc' hb⟩

theorem NStep.swap {s t : S2} (h : NStep s t) : NStep (s.2, s.1) (t.2, t.1) := by
  cases h with
  | ok h1 h2 h3 => exact .ok h1.symm h2.symm h3.symm
  | splitL h1 h2 h3 h4 => exact .splitR h1.symm (fun h => h2 h.symm) h3 h4
  | splitR h1 h2 h3 h4 => exact .splitL h1.symm (fun h => h2 h.symm) h3 h4

theorem WF.swap {s : S2} (h : WF s) : WF (s.2, s.1) := by
  induction h with
  | intro s _ ih =>
  refine Acc.intro _ fun t ht => ?_
  have h2 : NStep s (t.2, t.1) := by simpa using ht.swap
  have h3 : WF t := by simpa using ih _ h2
  exact h3

theorem WF.swap' {B1 B2 : List Edge} (h : WF (B2, B1)) : WF (B1, B2) := h.swap

theorem WF_type {f z g w : STerm} {L1 L2 : List Edge} (h : ¬ (RayFin f ↔ RayFin g)) :
    WF ((f, z) :: L1, (g, w) :: L2) :=
  Acc.intro _ fun t ht => by cases ht <;> contradiction

theorem WF_bad_aux {z w : STerm} (hzw : ¬ BT z w) : ∀ (n : ℕ) (f g u u' : STerm) (d e : ℕ)
    (L1 L2 : List Edge), d + e = n → RayN d f u → RayN e g u' → clock u = clock u' →
    (u = u' ∨ ((¬ ∃ y, RayStep y u) ∧ ¬ ∃ y, RayStep y u')) →
    WF ((f, z) :: L1, (g, w) :: L2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f g u u' d e L1 L2 hn hd he hc hterm
  have cf := clock_rayN hd
  have cg := clock_rayN he
  refine Acc.intro _ fun t ht => ?_
  cases ht with
  | ok _ _ h3 => exact absurd h3 hzw
  | @splitL _ _ _ _ x y _ _ _ hfg hle hxy =>
    cases d with
    | zero =>
      simp only [RayN] at hd
      subst hd
      cases e with
      | zero =>
        simp only [RayN] at he
        subst he
        rcases hterm with rfl | ⟨hu, -⟩
        · exact absurd (BT.refl _) hfg
        · exact absurd ⟨y, x, hxy⟩ hu
      | succ e => push_cast at cf cg; omega
    | succ d =>
      obtain ⟨y', hy', hd'⟩ := hd
      cases rayStep_det hy' ⟨x, hxy⟩
      exact ih (d + e) (by omega) _ _ u u' d e _ _ rfl hd' he hc hterm
  | @splitR _ _ _ _ a b _ _ _ hfg hle hab =>
    cases e with
    | zero =>
      simp only [RayN] at he
      subst he
      cases d with
      | zero =>
        simp only [RayN] at hd
        subst hd
        rcases hterm with rfl | ⟨-, hu⟩
        · exact absurd (BT.refl _) hfg
        · exact absurd ⟨b, a, hab⟩ hu
      | succ d => push_cast at cf cg; omega
    | succ e =>
      obtain ⟨y', hy', he'⟩ := he
      cases rayStep_det hy' ⟨a, hab⟩
      exact ih (d + e) (by omega) _ _ u u' d e _ _ rfl hd he' hc hterm

theorem WF_bad {f z g w : STerm} {L1 L2 : List Edge} (hzw : ¬ BT z w) :
    WF ((f, z) :: L1, (g, w) :: L2) := by
  by_cases hty : RayFin f ↔ RayFin g
  swap
  · exact WF_type hty
  rcases rayFin_or_rayZ f with ⟨d, u, hd, hu⟩ | ⟨k, ⟨m, n⟩, hk⟩
  · obtain ⟨e, u', he, hu'⟩ := hty.1 ⟨d, u, hd, hu⟩
    have c1 := clock_fin (rayN_zero u) hu
    have c2 := clock_fin (rayN_zero u') hu'
    exact WF_bad_aux hzw _ f g u u' d e L1 L2 rfl hd he (by rw [c1, c2]) (Or.inr ⟨hu, hu'⟩)
  · rcases rayFin_or_rayZ g with hg | ⟨k', ⟨m', n'⟩, hk'⟩
    · exact absurd (hty.2 hg) (not_rayFin_of_rayZ ⟨k, _, hk⟩)
    obtain ⟨d1, h1⟩ := Z_reach m n (max n n') (le_max_left _ _)
    obtain ⟨d2, h2⟩ := Z_reach m' n' (max n n') (le_max_right _ _)
    exact WF_bad_aux hzw _ f g _ _ (k + d1) (k' + d2) L1 L2 rfl (RayN.add hk h1)
      (RayN.add hk' h2) rfl (Or.inl rfl)

inductive Sp1 : List Edge → List Edge → Prop
  | here {f z x y : STerm} {C : List Edge} : HEval f (.app (.app .s x) y) →
      Sp1 ((f, z) :: C) ((y, z) :: (.app x z, .app y z) :: C)
  | there {e : Edge} {C C' : List Edge} : Sp1 C C' → Sp1 (e :: C) (e :: C')

theorem Sp1.append_left : ∀ (A : List Edge) {C C' : List Edge}, Sp1 C C' → Sp1 (A ++ C) (A ++ C')
  | [], _, _, h => h
  | _ :: A, _, _, h => .there (Sp1.append_left A h)

theorem heval_bin_inj {f x y x' y' : STerm} (h : HEval f (.app (.app .s x) y))
    (h' : HEval f (.app (.app .s x') y')) : x = x' ∧ y = y' := by
  have := HEval.deterministic h h'
  injection this with h1 h2
  injection h1 with _ h3
  exact ⟨h3, h2⟩

theorem wf_of_tg {r : S2} (h : Acc (TransGen fun t u => NStep u t) r) : WF r :=
  acc_transGen_iff.1 h

theorem WF_of_sp1_aux : ∀ (r : S2), Acc (TransGen fun t u => NStep u t) r →
    ∀ B1, Sp1 B1 r.1 → WF (B1, r.2) := by
  intro r hr
  induction hr with
  | intro r hacc ih =>
  have hwf : ∀ q, TransGen (fun t u => NStep u t) q r → WF q := fun q hq => wf_of_tg (hacc q hq)
  intro B1 hsp
  obtain ⟨R1, B2⟩ := r
  change Sp1 B1 R1 at hsp
  change WF (B1, B2)
  refine Acc.intro _ fun s' hs => ?_
  cases hsp with
  | @there e C C' hC =>
    cases hs with
    | ok h1 h2 h3 => exact ih _ (.single (.ok h1 h2 h3)) C hC
    | splitL h1 h2 h3 h4 => exact ih _ (.single (.splitL h1 h2 h3 h4)) _ (.there (.there hC))
    | splitR h1 h2 h3 h4 => exact ih _ (.single (.splitR h1 h2 h3 h4)) _ (.there hC)
  | @here f z x y C hf =>
    obtain ⟨cy1, cy2⟩ := clock_step ⟨x, hf⟩
    cases hs with
    | @ok _ _ g w _ L2 h1 h2 h3 =>
      obtain ⟨a, b, hg, hxa, hyb⟩ := BT_bin h2 hf
      obtain ⟨cfg1, cfg2⟩ := clock_BT h2
      have hyg : ¬ BT y g := fun h => by have := (clock_BT h).2; omega
      have s1 : NStep ((y, z) :: (.app x z, .app y z) :: C, (g, w) :: L2)
          ((y, z) :: (.app x z, .app y z) :: C, (b, w) :: (.app a w, .app b w) :: L2) :=
        .splitR (cy1.symm.trans h1) hyg (by omega) hg
      have s2 : NStep ((y, z) :: (.app x z, .app y z) :: C, (b, w) :: (.app a w, .app b w) :: L2)
          ((.app x z, .app y z) :: C, (.app a w, .app b w) :: L2) :=
        .ok (clock_BT hyb).1 hyb h3
      have hxz := BT_app hxa h3
      have s3 : NStep ((.app x z, .app y z) :: C, (.app a w, .app b w) :: L2) (C, L2) :=
        .ok (clock_BT hxz).1 hxz (BT_app hyb h3)
      exact hwf _ (.head s3 (.head s2 (.single s1)))
    | @splitL _ _ _ _ x' y' _ _ h1 h2 h3 h4 =>
      obtain ⟨rfl, rfl⟩ := heval_bin_inj hf h4
      exact wf_of_tg (Acc.intro _ hacc)
    | @splitR _ _ g w a b _ L2 h1 h2 h3 h4 =>
      have hyg : ¬ BT y g := fun h => by have := (clock_BT h).2; omega
      have s1 : NStep ((y, z) :: (.app x z, .app y z) :: C, (g, w) :: L2)
          ((y, z) :: (.app x z, .app y z) :: C, (b, w) :: (.app a w, .app b w) :: L2) :=
        .splitR (cy1.symm.trans h1) hyg (by omega) h4
      exact ih _ (.single s1) _ (.here hf)

theorem WF_of_sp1 {B1 B1' B2 : List Edge} (h : WF (B1', B2)) (hs : Sp1 B1 B1') : WF (B1, B2) :=
  WF_of_sp1_aux (B1', B2) h.transGen B1 hs

theorem WF_of_sp1_right {B1 B2 B2' : List Edge} (h : WF (B1, B2')) (hs : Sp1 B2 B2') :
    WF (B1, B2) :=
  (WF_of_sp1 h.swap hs).swap

theorem exp_sp {t : SpTree} {e : Edge} {P : List Edge} (h : Exp t e P) :
    ∀ A C : List Edge, ReflTransGen Sp1 (A ++ e :: C) (A ++ P.reverse ++ C) := by
  induction h with
  | leaf e => intro A C; simp; exact .refl
  | @node l r f z x y P Q hf _ _ ih1 ih2 =>
    intro A C
    have s0 : Sp1 (A ++ (f, z) :: C) (A ++ (y, z) :: (.app x z, .app y z) :: C) :=
      Sp1.append_left A (.here hf)
    have s1 := ih2 A ((.app x z, .app y z) :: C)
    have s2 := ih1 (A ++ Q.reverse) C
    simp only [List.reverse_append, List.append_assoc] at s1 s2 ⊢
    exact .head s0 (s1.trans s2)

theorem WF_of_star_left {B1 B1' B2 : List Edge} (hs : ReflTransGen Sp1 B1 B1') (h : WF (B1', B2)) :
    WF (B1, B2) := by
  induction hs using ReflTransGen.head_induction_on with
  | refl => exact h
  | head h1 _ ih => exact WF_of_sp1 ih h1

theorem WF_of_star_right {B1 B2 B2' : List Edge} (hs : ReflTransGen Sp1 B2 B2') (h : WF (B1, B2')) :
    WF (B1, B2) :=
  (WF_of_star_left hs h.swap).swap

theorem WF_of_exp_left {t : SpTree} {e : Edge} {P A C B2 : List Edge} (h : Exp t e P)
    (hw : WF (A ++ P.reverse ++ C, B2)) : WF (A ++ e :: C, B2) :=
  WF_of_star_left (exp_sp h A C) hw

theorem WF_of_exp_right {t : SpTree} {e : Edge} {P A C B1 : List Edge} (h : Exp t e P)
    (hw : WF (B1, A ++ P.reverse ++ C)) : WF (B1, A ++ e :: C) :=
  WF_of_star_right (exp_sp h A C) hw

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

inductive InP : STerm → Prop
  | un (b : STerm) : InP (.app .s b)
  | up {f p : STerm} : HEval f (.app (.app .s .s) p) → InP p → InP f

def Marked (f : STerm) : Prop := ∃ x y, HEval f (.app (.app .s x) y) ∧ InP x ∧ InP y

def Stable (f : STerm) : Prop := ∀ x y, ¬ HEval f (.app (.app .s x) y)

def Cold (v : STerm) : Prop := ¬ RayReach v .s

def Internal (v : STerm) : Prop := Cold v ∧ ¬ InP v

theorem heval_Sb (b : STerm) : HEval (.app .s b) (.app .s b) := heval_head (Or.inr (Or.inl ⟨b, rfl⟩))

theorem stable_Sb (b : STerm) : Stable (.app .s b) := fun x y h => by
  have := HEval.deterministic h (heval_Sb b)
  cases this

theorem not_rayStep_Sb (b y : STerm) : ¬ RayStep y (.app .s b) := fun ⟨x, h⟩ => stable_Sb b x y h

theorem not_InP_s : ¬ InP .s := by
  intro h
  cases h with
  | up hf _ => cases heval_s_iff.1 hf

theorem InP.step {p q : STerm} (h : InP p) (hs : RayStep q p) : InP q := by
  cases h with
  | un b => exact absurd hs (not_rayStep_Sb b q)
  | up hf hp =>
    obtain ⟨x, hx⟩ := hs
    obtain ⟨-, h2⟩ := heval_bin_inj hf hx
    exact h2 ▸ hp

theorem InP.reach {p q : STerm} (h : InP p) (hr : RayReach p q) : InP q := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact ih.step hs

theorem InP.not_s_reach {p : STerm} (h : InP p) : ¬ RayReach p .s := fun hr => not_InP_s (h.reach hr)

theorem InP.app_reach {p : STerm} (h : InP p) (z : STerm) : RayReach (.app p z) z := by
  induction h with
  | un b => exact ReflTransGen.single ⟨b, .unary (heval_Sb b)⟩
  | @up f p hf _ ih => exact ReflTransGen.head ⟨z, .jump hf (heval_lit _ _)⟩ ih

theorem InP.reach_unary {p : STerm} (h : InP p) : ∃ b, RayReach p (.app .s b) := by
  induction h with
  | un b => exact ⟨b, .refl⟩
  | up hf _ ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨b, .head ⟨.s, hf⟩ hb⟩

theorem InP.bt {p q : STerm} (h : InP p) (hb : BT p q) : InP q := by
  induction h generalizing q with
  | un b =>
    obtain ⟨x', hq, -⟩ := BT_un hb (heval_Sb b)
    rw [heval_to_Sx hq x' rfl]
    exact .un x'
  | up hf _ ih =>
    obtain ⟨a, c, hq, hsa, hpc⟩ := BT_bin hb hf
    have ha : a = .s := heval_to_s (BT_s hsa HEval.s)
    subst ha
    exact .up hq (ih hpc)

theorem Marked.not_InP {f : STerm} (hm : Marked f) : ¬ InP f := by
  obtain ⟨x, y, hf, hx, -⟩ := hm
  intro h
  cases h with
  | un b => exact stable_Sb b x y hf
  | up hf' _ =>
    obtain ⟨h1, -⟩ := heval_bin_inj hf' hf
    exact not_InP_s (h1 ▸ hx)

theorem Marked.bt {f g : STerm} (hm : Marked f) (hb : BT f g) : Marked g := by
  obtain ⟨x, y, hf, hx, hy⟩ := hm
  obtain ⟨a, c, hg, hxa, hyc⟩ := BT_bin hb hf
  exact ⟨a, c, hg, hx.bt hxa, hy.bt hyc⟩

theorem stable_rayFin {f : STerm} (h : Stable f) : RayFin f :=
  ⟨0, f, rfl, fun ⟨y, x, hx⟩ => h x y hx⟩

theorem rayFin_of_reach_unary {f b : STerm} (h : RayReach f (.app .s b)) : RayFin f := by
  obtain ⟨k, hk⟩ := rayReach_iff.1 h
  exact ⟨k, _, hk, fun ⟨y, hy⟩ => not_rayStep_Sb b y hy⟩

theorem Marked.rayFin {f : STerm} (hm : Marked f) : RayFin f := by
  obtain ⟨x, y, hf, -, hy⟩ := hm
  obtain ⟨b, hb⟩ := hy.reach_unary
  exact rayFin_of_reach_unary (.head ⟨x, hf⟩ hb)

theorem Z_not_rayFin (m n : ℕ) : ¬ RayFin (Z m n) := not_rayFin_Zs (m, n)

theorem Z_not_stable (m n : ℕ) : ¬ Stable (Z m n) := fun h => Z_not_rayFin m n (stable_rayFin h)

theorem Z_not_marked (m n : ℕ) : ¬ Marked (Z m n) := fun h => Z_not_rayFin m n h.rayFin

theorem Marked.not_stable {f : STerm} (hm : Marked f) : ¬ Stable f := by
  obtain ⟨x, y, hf, -, -⟩ := hm
  exact fun h => h x y hf

theorem marked_unique {t f f' : STerm} {k k' : ℕ} (h : RayN k t f) (h' : RayN k' t f')
    (hm : Marked f) (hm' : Marked f') : k = k' := by
  wlog hkk : k ≤ k' generalizing k k' f f'
  · exact (this h' h hm' hm (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
  obtain ⟨u, hu, hd⟩ := RayN.split h'
  cases RayN.det h hu
  cases d with
  | zero => rfl
  | succ d =>
    obtain ⟨y', hy', hd'⟩ := hd
    obtain ⟨x, y, hf, -, hy⟩ := hm
    cases rayStep_det hy' ⟨x, hf⟩
    exact absurd (hy.reach (rayReach_iff.2 ⟨d, hd'⟩)) hm'.not_InP

theorem ret_match {z w f g : STerm} (hzw : BT z w) (hf : Marked f) (hz : RayReach z f)
    (hg : Marked g) (hw : RayReach w g) : BT f g := by
  obtain ⟨k, hk⟩ := rayReach_iff.1 hz
  obtain ⟨k', hk'⟩ := rayReach_iff.1 hw
  obtain ⟨g', hg', hfg'⟩ := BT_rayN hzw hk
  have := marked_unique hg' hk' (hf.bt hfg') hg
  subst this
  cases RayN.det hg' hk'
  exact hfg'

theorem rayReach_total {v a b : STerm} (ha : RayReach v a) (hb : RayReach v b) :
    RayReach a b ∨ RayReach b a :=
  ReflTransGen.total_of_right_unique (fun _ _ _ h1 h2 => rayStep_det h1 h2) ha hb

theorem s_reach {u : STerm} (h : RayReach .s u) : u = .s := by
  rcases ReflTransGen.cases_head h with h | ⟨c, hc, -⟩
  · exact h.symm
  · obtain ⟨x, hx⟩ := hc
    cases heval_s_iff.1 hx

theorem Internal.of_reach {v u : STerm} (hr : RayReach v u) (hu : Internal u) : Internal v := by
  refine ⟨fun hs => ?_, fun hp => hu.2 (hp.reach hr)⟩
  rcases rayReach_total hr hs with h | h
  · exact hu.1 h
  · cases s_reach h
    exact hu.1 .refl

theorem Marked.internal {f : STerm} (hm : Marked f) : Internal f := by
  refine ⟨fun hs => ?_, hm.not_InP⟩
  obtain ⟨x, y, hf, -, hy⟩ := hm
  rcases ReflTransGen.cases_head hs with h | ⟨c, hc, hcs⟩
  · subst h
    cases heval_s_iff.1 hf
  · cases rayStep_det hc ⟨x, hf⟩
    exact hy.not_s_reach hcs

theorem exp_P {y : STerm} (hy : InP y) (z : STerm) :
    ∃ b t P A, Exp t (y, z) P ∧ P.reverse = (.app .s b, z) :: A ∧ RayReach y (.app .s b) ∧
      ∀ a ∈ A, a.1 = .app .s z ∧ RayReach a.2 z := by
  induction hy with
  | un b => exact ⟨b, .leaf, [(.app .s b, z)], [], .leaf _, rfl, .refl, by simp⟩
  | @up f p hf hp ih =>
    obtain ⟨b, t, Q, A, hQ, hQr, hpb, hA⟩ := ih
    refine ⟨b, .node t .leaf, [(.app .s z, .app p z)] ++ Q, A ++ [(.app .s z, .app p z)],
      .node hf (.leaf _) hQ, by simp [hQr], .head ⟨.s, hf⟩ hpb, ?_⟩
    intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hA a ha
    · exact ⟨rfl, hp.app_reach z⟩

theorem exp_desc {t f : STerm} (h : RayReach t f) (w : STerm) :
    ∃ tr P S, Exp tr (t, w) P ∧ P.reverse = (f, w) :: S ∧
      ∀ e ∈ S, ∃ u v, e = (.app u w, .app v w) ∧ RayReach v f := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨.leaf, [(f, w)], [], .leaf _, rfl, by simp⟩
  | @head a c hs hr ih =>
    obtain ⟨u, hu⟩ := hs
    obtain ⟨tr, Q, S, hQ, hQr, hS⟩ := ih
    refine ⟨.node tr .leaf, [(.app u w, .app c w)] ++ Q, S ++ [(.app u w, .app c w)],
      .node hu (.leaf _) hQ, by simp [hQr], ?_⟩
    intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hS e he
    · exact ⟨u, c, rfl, hr⟩

theorem exp_Z (w : STerm) : ∀ (j : ℕ) (s : ℕ × ℕ), ∃ tr P S, Exp tr (Zs s, w) P ∧
    P.reverse = (Zs (zstep^[j] s), w) :: S ∧
    ∀ e ∈ S, ∃ i p q, e = (.app (G i) w, .app (Z p q) w) := by
  intro j
  induction j with
  | zero => intro s; exact ⟨.leaf, [(Zs s, w)], [], .leaf _, rfl, by simp⟩
  | succ j ih =>
    intro s
    obtain ⟨tr, Q, S, hQ, hQr, hS⟩ := ih (zstep s)
    refine ⟨.node tr .leaf, [(.app (G (zlab s)) w, .app (Zs (zstep s)) w)] ++ Q,
      S ++ [(.app (G (zlab s)) w, .app (Zs (zstep s)) w)], .node (heval_Zs s) (.leaf _) hQ, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      simp [hQr]
    · intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hS e he
      · exact ⟨zlab s, (zstep s).1, (zstep s).2, rfl⟩

theorem exp_ret {f z : STerm} (hm : Marked f) (hz : RayReach z f) :
    ∃ b y tr P A S, Exp tr (f, z) P ∧ P.reverse = (.app .s b, z) :: A ++ (f, .app y z) :: S ∧
      RayReach z (.app .s b) ∧ (∀ a ∈ A, a.1 = .app .s z ∧ RayReach a.2 z) ∧
      (∀ e ∈ S, ∃ u v, e = (.app u (.app y z), .app v (.app y z)) ∧ Internal v ∧
        Internal (.app y z)) ∧ RayReach (.app y z) f := by
  have hint := hm.internal
  obtain ⟨x, y, hf, hx, hy⟩ := hm
  obtain ⟨b, t1, Q, A, hQ, hQr, hyb, hA⟩ := exp_P hy z
  have hxz : RayReach (.app x z) f := (hx.app_reach z).trans hz
  obtain ⟨t2, P, S, hP, hPr, hS⟩ := exp_desc hxz (.app y z)
  have hyz : RayReach (.app y z) f := (hy.app_reach z).trans hz
  refine ⟨b, y, .node t1 t2, P ++ Q, A, S, .node hf hP hQ, by simp [hQr, hPr],
    hz.trans (.head ⟨x, hf⟩ hyb), hA, ?_, hyz⟩
  intro e he
  obtain ⟨u, v, rfl, hv⟩ := hS e he
  exact ⟨u, v, rfl, Internal.of_reach hv hint, Internal.of_reach hyz hint⟩

theorem refine_list (Q : Edge → Prop) : ∀ L : List Edge,
    (∀ e ∈ L, ∃ t P, Exp t e P ∧ ∀ e' ∈ P, Q e') → ∀ A C : List Edge,
    ∃ L', ReflTransGen Sp1 (A ++ L ++ C) (A ++ L' ++ C) ∧ ∀ e ∈ L', Q e
  | [], _, A, C => ⟨[], .refl, by simp⟩
  | e :: L, h, A, C => by
    obtain ⟨t, P, hP, hQ⟩ := h e (by simp)
    obtain ⟨L', h1, h2⟩ := refine_list Q L (fun e' he' => h e' (by simp [he'])) (A ++ P.reverse) C
    refine ⟨P.reverse ++ L', ?_, ?_⟩
    · have s0 := exp_sp hP A (L ++ C)
      simp only [List.append_assoc, List.cons_append] at s0 h1 ⊢
      exact s0.trans h1
    · intro e' he'
      rcases List.mem_append.1 he' with he' | he'
      · exact hQ e' (List.mem_reverse.1 he')
      · exact h2 e' he'

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def IsPairT (f : STerm) : Prop := ∃ m n, f = Z m n

def Ret (e : Edge) : Prop := Marked e.1 ∧ RayReach e.2 e.1

def Leaf (e : Edge) : Prop := Stable e.1 ∨ IsPairT e.1 ∨ Ret e

open Classical in
noncomputable def pg (z : STerm) : ℕ := if IsTower z then 3 else if HasHead z then 2 else 1

open Classical in
noncomputable def grade (e : Edge) : ℕ := if Ret e then 4 else if IsPairT e.1 then pg e.2 else 0

theorem pg_bounds (z : STerm) : 1 ≤ pg z ∧ pg z ≤ 3 := by
  unfold pg; split_ifs <;> omega

theorem grade_ret {e : Edge} (h : Ret e) : grade e = 4 := by simp [grade, h]

theorem grade_pair {e : Edge} (h : IsPairT e.1) : grade e = pg e.2 := by
  have : ¬ Ret e := fun h' => by
    obtain ⟨m, n, he⟩ := h
    exact Z_not_marked m n (he ▸ h'.1)
  simp [grade, this, h]

theorem grade_stable {e : Edge} (h : Stable e.1) : grade e = 0 := by
  have h1 : ¬ Ret e := fun h' => h'.1.not_stable h
  have h2 : ¬ IsPairT e.1 := fun ⟨m, n, he⟩ => Z_not_stable m n (he ▸ h)
  simp [grade, h1, h2]

noncomputable def cnt (k : ℕ) (L : List Edge) : ℕ := L.countP fun e => decide (grade e = k)

theorem cnt_cons (k : ℕ) (e : Edge) (L : List Edge) :
    cnt k (e :: L) = cnt k L + if grade e = k then 1 else 0 := by
  simp [cnt, List.countP_cons]

theorem cnt_append (k : ℕ) (L M : List Edge) : cnt k (L ++ M) = cnt k L + cnt k M := by
  simp [cnt, List.countP_append]

theorem cnt_zero {L : List Edge} {g k : ℕ} (h : ∀ e ∈ L, grade e < g) (hk : g ≤ k) : cnt k L = 0 := by
  unfold cnt
  rw [List.countP_eq_zero]
  intro e he
  have := h e he
  simp only [decide_eq_true_eq]
  omega

abbrev N5 := ℕ × ℕ × ℕ × ℕ × ℕ

def LexR : N5 → N5 → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))))

theorem lexR_wf : WellFounded LexR :=
  WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt
    (WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt)))

theorem lexR_of {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℕ}
    (h : a1 < b1 ∨ (a1 = b1 ∧ (a2 < b2 ∨ (a2 = b2 ∧ (a3 < b3 ∨ (a3 = b3 ∧
      (a4 < b4 ∨ (a4 = b4 ∧ a5 < b5)))))))) :
    LexR (a1, a2, a3, a4, a5) (b1, b2, b3, b4, b5) := by
  simpa [LexR, Prod.lex_def] using h

noncomputable def mu (s : S2) : N5 :=
  (cnt 4 s.1 + cnt 4 s.2, cnt 3 s.1 + cnt 3 s.2, cnt 2 s.1 + cnt 2 s.2, cnt 1 s.1 + cnt 1 s.2,
    s.1.length + s.2.length)

def Leafs (s : S2) : Prop := (∀ e ∈ s.1, Leaf e) ∧ ∀ e ∈ s.2, Leaf e

def HPairUp : Prop := ∀ (z : STerm) (j p q : ℕ), ∃ t P,
  Exp t (.app (G j) z, .app (Z p q) z) P ∧ ∀ e ∈ P, Leaf e ∧ grade e < pg z

def HSide : Prop := ∀ u v w : STerm, Internal v → Internal w → ∃ t P,
  Exp t (.app u w, .app v w) P ∧ ∀ e ∈ P, Leaf e ∧ grade e < 4

def HNoUnary : Prop := ∀ z b : STerm, RayReach z (.app .s b) → ¬ BT z b

def HSubdiv : Prop := ∀ e : Edge, ∃ t P, Exp t e P ∧ ∀ e' ∈ P, Leaf e'

theorem WF_nilL (B2 : List Edge) : WF ([], B2) := Acc.intro _ fun t ht => by cases ht

theorem WF_nilR (B1 : List Edge) : WF (B1, []) := Acc.intro _ fun t ht => by cases ht

theorem WF_stable {f z g w : STerm} {C D : List Edge} (hf : Stable f) (hg : Stable g)
    (h : BT f g → BT z w → WF (C, D)) : WF ((f, z) :: C, (g, w) :: D) :=
  Acc.intro _ fun t ht => by
    cases ht with
    | ok _ h2 h3 => exact h h2 h3
    | splitL _ _ _ h4 => exact absurd h4 (hf _ _)
    | splitR _ _ _ h4 => exact absurd h4 (hg _ _)

theorem bt_unary {a b : STerm} (h : BT (.app .s a) (.app .s b)) : BT a b := by
  obtain ⟨x', hx, hax⟩ := BT_un h (heval_Sb a)
  have := HEval.deterministic hx (heval_Sb b)
  injection this with _ e
  exact e ▸ hax

theorem BT_ray_end {v w b b' : STerm} (hv : RayReach v (.app .s b)) (hw : RayReach w (.app .s b'))
    (h : BT v w) : BT b b' := by
  obtain ⟨k, hk⟩ := rayReach_iff.1 hv
  obtain ⟨u, hu, hbu⟩ := BT_rayN h hk
  obtain ⟨k', hk'⟩ := rayReach_iff.1 hw
  have hut : ¬ ∃ y, RayStep y u := fun ⟨y, hy⟩ => by
    obtain ⟨y', hy', -⟩ := BT_rayStep hbu.symm hy
    exact not_rayStep_Sb b y' hy'
  have := rayFin_len hu hut hk' (fun ⟨y, hy⟩ => not_rayStep_Sb b' y hy)
  subst this
  cases RayN.det hu hk'
  exact bt_unary hbu

theorem block (H4 : HNoUnary) {z b : STerm} (hzb : RayReach z (.app .s b)) (Rest : List Edge)
    (Good : List Edge → Prop) (hGood : ∀ D, Good D → (∀ e ∈ D, Leaf e) → WF (Rest, D))
    (hcl : ∀ g w D, Stable g → Good ((g, w) :: D) → Good D) :
    ∀ A : List Edge, (∀ a ∈ A, a.1 = .app .s z ∧ RayReach a.2 (.app .s b)) →
      ∀ D, Good D → (∀ e ∈ D, Leaf e) → WF (A ++ Rest, D) := by
  intro A
  induction A with
  | nil => intro _ D hD hl; exact hGood D hD hl
  | cons a A ih =>
    intro hA D hD hl
    obtain ⟨c, v⟩ := a
    obtain ⟨hc, hv⟩ := hA _ List.mem_cons_self
    simp only at hc hv
    subst hc
    have hA' : ∀ a ∈ A, a.1 = .app .s z ∧ RayReach a.2 (.app .s b) :=
      fun a h => hA a (List.mem_cons_of_mem _ h)
    cases D with
    | nil => exact WF_nilR _
    | cons e D =>
      obtain ⟨g, w⟩ := e
      have hle := hl _ List.mem_cons_self
      have hl' : ∀ e ∈ D, Leaf e := fun e h => hl e (List.mem_cons_of_mem _ h)
      rcases hle with hg | ⟨m, n, hg⟩ | ⟨hg, hw⟩
      · exact WF_stable (stable_Sb z) hg fun _ _ => ih hA' D (hcl g w D hg hD) hl'
      · simp only at hg
        subst hg
        exact WF_type fun h => Z_not_rayFin m n (h.1 (stable_rayFin (stable_Sb z)))
      · simp only at hg hw
        obtain ⟨b', y', tr, P, A2, S2, hP, hPr, hwb, -, -, -⟩ := exp_ret hg hw
        apply WF_of_exp_right (A := []) (C := D) hP
        rw [List.nil_append, hPr]
        refine WF_stable (stable_Sb z) (stable_Sb b') fun h1 h2 => ?_
        have hzb' := bt_unary h1
        have hbb := BT_ray_end hv hwb h2
        exact absurd (hzb'.trans hbb.symm) (H4 z b hzb)

theorem cnt4_lt (L : List Edge) (h : ∀ e ∈ L, Leaf e ∧ grade e < 4) : cnt 4 L = 0 :=
  cnt_zero (fun e he => (h e he).2) le_rfl

theorem rs (H3 : HSide) (H4 : HNoUnary) (K : ℕ)
    (IHK : ∀ s : S2, Leafs s → cnt 4 s.1 + cnt 4 s.2 < K → WF s) :
    ∀ (n : ℕ) (D0 : List Edge), D0.length ≤ n → ∀ f z C, Ret (f, z) → (∀ e ∈ C, Leaf e) →
      (∀ e ∈ D0, Leaf e) → cnt 4 ((f, z) :: C) + cnt 4 D0 ≤ K → WF ((f, z) :: C, D0) := by
  intro n
  induction n with
  | zero =>
    intro D0 hn f z C _ _ _ _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)]
    exact WF_nilR _
  | succ n ih =>
    intro D0 hn f z C hret hC hD0 hK
    cases D0 with
    | nil => exact WF_nilR _
    | cons e D1 =>
      obtain ⟨g, w⟩ := e
      by_cases hzw : BT z w
      swap
      · exact WF_bad hzw
      have hD1 : ∀ e ∈ D1, Leaf e := fun e h => hD0 e (List.mem_cons_of_mem _ h)
      have hf4 : grade (f, z) = 4 := grade_ret hret
      rcases hD0 _ List.mem_cons_self with hg | ⟨m, n', hg⟩ | hgr
      ·
        have hg4 : grade (g, w) = 0 := grade_stable hg
        obtain ⟨b, y, tr, P, A, S, hP, hPr, hzb, hA, hS, hyzf⟩ := exp_ret hret.1 hret.2
        have hSref : ∀ e ∈ S, ∃ t P, Exp t e P ∧ ∀ e' ∈ P, Leaf e' ∧ grade e' < 4 := by
          intro e he
          obtain ⟨u, v, rfl, hv, hw⟩ := hS e he
          exact H3 u v _ hv hw
        obtain ⟨S', hSS', hS'⟩ :=
          refine_list _ S hSref ((.app .s b, z) :: A ++ [(f, .app y z)]) C
        apply WF_of_exp_left (A := []) (C := C) hP
        rw [List.nil_append, hPr]
        simp only [List.append_assoc, List.cons_append,
          List.nil_append] at hSS' ⊢
        refine WF_of_star_left hSS' ?_
        refine WF_stable (stable_Sb b) hg fun _ _ => ?_
        have hS4 := cnt4_lt S' hS'
        refine block H4 hzb ((f, .app y z) :: (S' ++ C))
          (fun D => D.length ≤ n ∧ cnt 4 D ≤ cnt 4 D1) ?_ ?_ A ?_ D1 ⟨?_, le_rfl⟩ hD1
        · intro D hD hl
          refine ih D hD.1 f (.app y z) (S' ++ C) ⟨hret.1, hyzf⟩ ?_ hl ?_
          · intro e he
            rcases List.mem_append.1 he with he | he
            · exact (hS' e he).1
            · exact hC e he
          · have := hD.2
            have e1 : cnt 4 ((f, z) :: C) = cnt 4 C + 1 := by rw [cnt_cons, hf4]; simp
            have e2 : cnt 4 ((g, w) :: D1) = cnt 4 D1 := by rw [cnt_cons, hg4]; simp
            have e3 : cnt 4 ((f, .app y z) :: (S' ++ C)) = cnt 4 C + 1 := by
              rw [cnt_cons, grade_ret (e := (f, .app y z)) ⟨hret.1, hyzf⟩, cnt_append, hS4]; simp
            rw [e1, e2] at hK
            rw [e3]
            omega
        · intro g' w' D hg' hD
          refine ⟨by simp at hD; omega, ?_⟩
          have := hD.2
          rw [cnt_cons, grade_stable hg'] at this
          simpa using this
        · intro a ha
          obtain ⟨h1, h2⟩ := hA a ha
          exact ⟨h1, h2.trans hzb⟩
        · simp at hn; omega
      · simp only at hg
        subst hg
        exact WF_type fun h => Z_not_rayFin m n' (h.1 hret.1.rayFin)
      ·
        have hfg := ret_match hzw hret.1 hret.2 hgr.1 hgr.2
        have hg4 : grade (g, w) = 4 := grade_ret hgr
        refine Acc.intro _ fun t ht => ?_
        cases ht with
        | ok _ _ _ =>
          refine IHK (C, D1) ⟨hC, hD1⟩ ?_
          have e1 : cnt 4 ((f, z) :: C) = cnt 4 C + 1 := by rw [cnt_cons, hf4]; simp
          have e2 : cnt 4 ((g, w) :: D1) = cnt 4 D1 + 1 := by rw [cnt_cons, hg4]; simp
          rw [e1, e2] at hK
          show cnt 4 C + cnt 4 D1 < K
          omega
        | splitL _ h2 _ _ => exact absurd hfg h2
        | splitR _ h2 _ _ => exact absurd hfg h2

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

inductive Sub (St : Edge → Prop) : Edge → Prop
  | stop {e : Edge} : St e → Sub St e
  | split {f z x y : STerm} : HEval f (.app (.app .s x) y) → Sub St (.app x z, .app y z) →
      Sub St (y, z) → Sub St (f, z)

theorem Sub.mono {St St' : Edge → Prop} (h : ∀ e, St e → St' e) {e : Edge} (hs : Sub St e) :
    Sub St' e := by
  induction hs with
  | stop h1 => exact .stop (h _ h1)
  | split hf _ _ ih1 ih2 => exact .split hf ih1 ih2

theorem Sub.exp {St : Edge → Prop} {e : Edge} (hs : Sub St e) :
    ∃ t P, Exp t e P ∧ ∀ e' ∈ P, St e' := by
  induction hs with
  | @stop e h1 => exact ⟨.leaf, [e], .leaf e, by simpa using h1⟩
  | split hf _ _ ih1 ih2 =>
    obtain ⟨t1, P1, h1, h1'⟩ := ih1
    obtain ⟨t2, P2, h2, h2'⟩ := ih2
    refine ⟨.node t2 t1, P1 ++ P2, .node hf h1 h2, fun e' he' => ?_⟩
    rcases List.mem_append.1 he' with h | h
    · exact h1' e' h
    · exact h2' e' h

def HL (t : STerm) : Prop := ¬ HasHead t

theorem HL.app {f : STerm} (h : HL f) (z : STerm) : HL (.app f z) := by
  rintro ⟨V, hV⟩
  cases hV with
  | nullary hf => exact h ⟨_, hf⟩
  | unary hf => exact h ⟨_, hf⟩
  | jump hf _ => exact h ⟨_, hf⟩

theorem HL.stable {f : STerm} (h : HL f) : Stable f := fun _ _ hf => h ⟨_, hf⟩

theorem tower_hasHead : ∀ k, HasHead (tower k)
  | 0 => ⟨_, .s⟩
  | k + 1 => ⟨_, heval_Sb (tower k)⟩

theorem HL.wide {t : STerm} (h : HL t) : ¬ IsTower t := fun ⟨k, hk⟩ => h (hk ▸ tower_hasHead k)

theorem tower_ready : ∀ k, Ready (tower k)
  | 0 => Or.inl rfl
  | _ + 1 => Or.inr (Or.inl ⟨_, rfl⟩)

theorem dull_wide {t : STerm} (h : ¬ Ready t) : ¬ IsTower t := fun ⟨k, hk⟩ => h (hk ▸ tower_ready k)

theorem hl_of_dull {f z : STerm} (hf : ¬ Ready f) (hz : ¬ IsTower z) : HL (.app f z) :=
  fun ⟨V, hV⟩ => hf ((has_head_iff_ready hz).1 ⟨V, hV⟩)

theorem dull_of_wide2 {u v : STerm} (hu : ¬ IsTower u) (hv : ¬ IsTower v) : ¬ Ready (.app u v) :=
  fun h => hu ((ready_app_iff hv).1 h)

theorem hl3 {u v w : STerm} (hu : ¬ IsTower u) (hv : ¬ IsTower v) (hw : ¬ IsTower w) :
    HL (.app (.app u v) w) :=
  hl_of_dull (dull_of_wide2 hu hv) hw

theorem escape_aux {St : Edge → Prop} {z u : STerm} (hu : Sub St (u, z)) :
    ∀ k t, RayN k t u → (∀ t' a b, RayReach t t' → HEval t' (.app (.app .s a) b) → ¬ St (t', z) →
      Sub St (.app a z, .app b z)) → Sub St (t, z) := by
  intro k
  induction k with
  | zero =>
    intro t ht _
    simp only [RayN] at ht
    subst ht
    exact hu
  | succ k ih =>
    rintro t ⟨y, ⟨x, hx⟩, hk⟩ h
    by_cases hs : St (t, z)
    · exact .stop hs
    · exact .split hx (h t x y .refl hx hs) (ih y hk fun t' a b ht' => h t' a b (.head ⟨x, hx⟩ ht'))

theorem escape {St : Edge → Prop} {f z : STerm} (hst : ∀ e : Edge, Stable e.1 → St e)
    (hZ : ∀ m n, St (Z m n, z))
    (h : ∀ t a b, RayReach f t → HEval t (.app (.app .s a) b) → ¬ St (t, z) →
      Sub St (.app a z, .app b z)) :
    Sub St (f, z) := by
  rcases rayFin_or_rayZ f with ⟨k, u, hk, hu⟩ | ⟨k, s, hk⟩
  · exact escape_aux (.stop (hst (u, z) fun x y hx => hu ⟨y, x, hx⟩)) k f hk h
  · exact escape_aux (.stop (hZ s.1 s.2)) k f hk h

theorem edge_cases {St : Edge → Prop} (hst : ∀ e : Edge, Stable e.1 → St e) {x y : STerm}
    (hx : ¬ IsTower x) (hy : ¬ IsTower y) (c : STerm) :
    Sub St (.app c x, y) ∨
    (∃ a, c = .app .s a ∧
      (Sub St (x, y) → Sub St (.app a y, .app x y) → Sub St (.app c x, y))) ∨
    (∃ a, HEval c (.app (.app .s .s) a) ∧
      (Sub St (.app a x, y) → Sub St (.app x y, .app (.app a x) y) → Sub St (.app c x, y))) ∨
    (∃ a, HEval c (.app (.app .s T2) a) ∧
      (Sub St (.app x (.app a x), y) → Sub St (.app (.app a x) y, .app (.app x (.app a x)) y) →
        Sub St (.app c x, y))) ∨
    (∃ a, HEval c (.app (.app .s T3) a) ∧
      (Sub St (.app (.app a x) (.app x (.app a x)), y) → Sub St (.app c x, y))) := by
  have stopS : ∀ f w, Stable f → Sub St (f, w) := fun f w h => .stop (hst (f, w) h)
  by_cases hc : HasHead c
  swap
  · exact Or.inl (stopS _ _ (HL.stable (HL.app hc x)))
  obtain ⟨V, hV⟩ := hc
  rcases hV.isHead with rfl | ⟨a, rfl⟩ | ⟨u, b, rfl⟩
  · rw [heval_to_s hV]
    exact Or.inl (stopS _ _ (stable_Sb x))
  · rw [heval_to_Sx hV a rfl]
    exact Or.inr (Or.inl ⟨a, rfl, fun h1 h2 => .split (heval_lit a x) h2 h1⟩)
  · by_cases hu : IsTower u
    · obtain ⟨k, rfl⟩ := hu
      have hq := heval_tower_app (v := x) hV
      obtain _ | _ | _ | k := k
      · exact Or.inr (Or.inr (Or.inl ⟨b, hV, fun h1 h2 => .split hq h2 h1⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hV, fun h1 h2 => .split hq h2 h1⟩)))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hV, fun h1 => .split hq ?_ h1⟩)))
        exact stopS _ _ (HL.stable (hl_of_dull (dull_of_wide2 hx (wide_app hx)) hy))
      · refine Or.inl (.split hq ?_ ?_)
        · exact stopS _ _ (HL.stable (hl_of_dull (not_ready_qseq hx (k + 1)) hy))
        · have e : qseq x (.app b x) (k + 4) =
              .app (qseq x (.app b x) (k + 2)) (qseq x (.app b x) (k + 3)) := rfl
          refine stopS _ _ (HL.stable ?_)
          show HL (qseq x (.app b x) (k + 4))
          rw [e]
          exact hl_of_dull (not_ready_qseq hx k) (qseq_wide hx (k + 3))
    · refine Or.inl (stopS _ _ (HL.stable fun hh => ?_))
      obtain ⟨W, hW⟩ := hh
      rcases (has_head_iff_ready hx).1 ⟨W, hW⟩ with rfl | ⟨x', rfl⟩ | ⟨k, b', hk⟩
      · cases heval_s_iff.1 hV
      · exact stable_Sb x' u b hV
      · obtain ⟨rfl, -⟩ := heval_bin_inj hk hV
        exact hu ⟨k, rfl⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def St0 (e : Edge) : Prop := Stable e.1

def Bp (f : STerm) : Prop := ∀ y, ¬ IsTower y → Sub St0 (f, y)
def Up (f : STerm) : Prop := ∀ N, HL N → Sub St0 (f, N)
def Vp (x : STerm) : Prop := ∀ c, Up (.app c x)

theorem stop0 {f w : STerm} (h : Stable f) : Sub St0 (f, w) := .stop h

theorem hst0 : ∀ e : Edge, Stable e.1 → St0 e := fun _ h => h

theorem qseq_hl {a c : STerm} (ha : HL a) (hc : HL c) : ∀ r, HL (qseq a c r)
  | 0 => ha
  | 1 => hc
  | r + 2 => HL.app (qseq_hl ha hc r) _

theorem HL.dull {t : STerm} (h : HL t) : ¬ Ready t := by
  rintro (rfl | ⟨x, rfl⟩ | ⟨k, b, hb⟩)
  · exact h ⟨_, .s⟩
  · exact h ⟨_, heval_Sb x⟩
  · exact h ⟨_, hb⟩

theorem rstep_of {c a : STerm} {k : ℕ} (h : HEval c (.app (.app .s (tower k)) a)) : RStep a c :=
  ⟨_, h, k, rfl⟩

theorem item1a {M N : STerm} (hM : HL M) (hN : HL N) (c : STerm) : Bp (.app (.app c M) N) := by
  intro y hy
  by_cases hct : IsTower c
  · obtain ⟨k, rfl⟩ := hct
    cases k with
    | zero =>
      exact .split (heval_lit M N) (stop0 (HL.app hM y).stable) (stop0 hN.stable)
    | succ k =>
      have hq := heval_tower k M N
      have hl := qseq_hl hN (HL.app hM N)
      exact .split hq (stop0 (HL.app (hl k) y).stable) (stop0 (hl (k + 1)).stable)
  · exact stop0 (hl3 hct hM.wide hN.wide).stable

theorem item1b : ∀ (n : ℕ) (c M N : STerm), leaves c = n → HL M → HL N → Sub St0 (.app c M, N) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c M N hn hM hN
  rcases edge_cases hst0 hM.wide hN.wide c with h | ⟨a, rfl, h⟩ | ⟨a, hc, h⟩ | ⟨a, hc, h⟩ | ⟨a, hc, h⟩
  · exact h
  · refine h (stop0 hM.stable) (ih (leaves a) ?_ a N _ rfl hN (HL.app hM N))
    simp [leaves] at hn; omega
  · have := leaves_of_heval_SS hc a rfl
    exact h (ih (leaves a) (by omega) a M N rfl hM hN) (stop0 (HL.app hM N).stable)
  · exact h (stop0 (HL.app hM _).stable) (item1a hM hN a _ (HL.app (HL.app hM _) N).wide)
  · exact h (item1a hM (HL.app hM _) a N hN.wide)

theorem item1 {M : STerm} (hM : HL M) : Vp M := fun c N hN => item1b _ c M N rfl hM hN

theorem item2 {x : STerm} (hx : ¬ Ready x) (hU : Up x) : Vp x := by
  intro c
  induction c using rstep_wf.induction with
  | _ c ih =>
  intro N hN
  have hxw := dull_wide hx
  rcases edge_cases hst0 hxw hN.wide c with h | ⟨a, rfl, h⟩ | ⟨a, hc, h⟩ | ⟨a, hc, h⟩ | ⟨a, hc, h⟩
  · exact h
  · exact h (hU N hN) (item1 hN a _ (hl_of_dull hx hN.wide))
  · exact h (ih a (rstep_of (k := 0) hc) N hN) (stop0 (hl_of_dull hx hN.wide).stable)
  · exact h (stop0 (hl_of_dull hx (wide_app hxw)).stable)
      (item1 hN (.app a x) _ (HL.app (hl_of_dull hx (wide_app hxw)) N))
  · exact h (item1 (hl_of_dull hx (wide_app hxw)) (.app a x) N hN)

theorem item3 {y M : STerm} (hy : ¬ IsTower y) (hV : Vp y) (hM : HL M) (c : STerm) :
    Sub St0 (.app c M, y) := by
  induction c using rstep_wf.induction with
  | _ c ih =>
  rcases edge_cases hst0 hM.wide hy c with h | ⟨a, rfl, h⟩ | ⟨a, hc, h⟩ | ⟨a, hc, h⟩ | ⟨a, hc, h⟩
  · exact h
  · exact h (stop0 hM.stable) (hV a _ (HL.app hM y))
  · exact h (ih a (rstep_of (k := 0) hc)) (stop0 (HL.app hM y).stable)
  · exact h (stop0 (HL.app hM _).stable) (hV (.app a M) _ (HL.app (HL.app hM _) y))
  · exact h (item1a hM (HL.app hM _) a y hy)

theorem item4a {v M u : STerm} (hv : IsTower v) (hM : HL M) (hu : ¬ IsTower u) (hU : Up u) :
    Up (.app (.app v M) u) := by
  intro N hN
  obtain ⟨k, rfl⟩ := hv
  have hMu : HL (.app M u) := HL.app hM u
  cases k with
  | zero =>
    exact .split (heval_lit M u) (stop0 (HL.app hM N).stable) (hU N hN)
  | succ k =>
    have hq := heval_tower k M u
    obtain _ | _ | _ | k := k
    · exact .split hq (item1 hN u _ (HL.app hMu N)) (stop0 hMu.stable)
    · exact .split hq (stop0 (HL.app hMu N).stable) (item1 hMu u N hN)
    · refine .split hq (stop0 (hl_of_dull (dull_of_wide2 hu hMu.wide) hN.wide).stable) ?_
      exact stop0 (HL.app hMu _).stable
    · have h3 : ∀ j, HL (qseq u (.app M u) (j + 3)) := by
        intro j
        cases j with
        | zero => exact HL.app hMu _
        | succ j =>
          have e : qseq u (.app M u) (j + 4) =
              .app (qseq u (.app M u) (j + 2)) (qseq u (.app M u) (j + 3)) := rfl
          rw [e]
          exact hl_of_dull (not_ready_qseq hu j) (qseq_wide hu (j + 3))
      exact .split hq (stop0 (HL.app (h3 k) N).stable) (stop0 (h3 (k + 1)).stable)

theorem item4b {v M : STerm} (hv : IsTower v) (hM : HL M) : Vp (.app v M) := by
  have hx : ¬ IsTower (.app v M) := wide_app hM.wide
  intro c
  induction c using rstep_wf.induction with
  | _ c ih =>
  intro N hN
  set x := STerm.app v M with hxdef
  have hUx : Up x := fun N' hN' => item1 hM v N' hN'
  have hxN : Vp (.app x N) :=
    item2 (dull_of_wide2 hx hN.wide) fun N' hN' => item1 hN x N' hN'
  rcases edge_cases hst0 hx hN.wide c with h | ⟨a, rfl, h⟩ | ⟨a, hc, h⟩ | ⟨a, hc, h⟩ | ⟨a, hc, h⟩
  · exact h
  · exact h (hUx N hN) (item3 (dull_wide (dull_of_wide2 hx hN.wide)) hxN hN a)
  · exact h (ih a (rstep_of (k := 0) hc) N hN) (item1a hM hN v _ (wide_app hN.wide))
  · have hUa : Up (.app x (.app a x)) := item4a hv hM (wide_app hx) (ih a (rstep_of (k := 1) hc))
    have hd : ¬ Ready (.app (.app x (.app a x)) N) :=
      dull_of_wide2 (wide_app (wide_app hx)) hN.wide
    exact h (hUa N hN) (item3 (dull_wide hd) (item2 hd fun N' hN' => item1 hN _ N' hN') hN _)
  · have hUa : Up (.app x (.app a x)) := item4a hv hM (wide_app hx) (ih a (rstep_of (k := 2) hc))
    exact h (item2 (dull_of_wide2 hx (wide_app hx)) hUa (.app a x) N hN)

theorem vM_all {M : STerm} (hM : HL M) (v : STerm) : Vp (.app v M) := by
  by_cases hv : IsTower v
  · exact item4b hv hM
  · exact item2 (dull_of_wide2 hv hM.wide) fun N hN => item1 hM v N hN

theorem hl_sub_headless {M N : STerm} (hM : HL M) (hN : HL N) (c : STerm) :
    Sub St0 (.app c M, N) := item1 hM c N hN

theorem hl_sub_pair {M : STerm} (hM : HL M) (f : STerm) :
    Sub (fun e => Stable e.1 ∨ (IsPairT e.1 ∧ e.2 = M)) (f, M) := by
  refine escape (fun e h => Or.inl h) (fun m n => Or.inr ⟨⟨m, n, rfl⟩, rfl⟩) ?_
  intro t a b _ _ _
  exact (item3 (wide_app hM.wide) (vM_all hM b) hM a).mono fun e h => Or.inl h

theorem G_wide : ∀ n, ¬ IsTower (G n)
  | 0 => wide_app_left (by simp [T2])
  | _ + 1 => wide_app_left (by simp [T2])

theorem Z_app_hl {z : STerm} (hz : ¬ IsTower z) (p q : ℕ) : HL (.app (Z p q) z) :=
  hl3 (G_wide p) (G_wide q) hz

theorem pg_hl {z : STerm} (h : HL z) : pg z = 1 := by
  simp [pg, h.wide, show ¬ HasHead z from h]

theorem pg_head {z : STerm} (hz : ¬ IsTower z) (h : HasHead z) : pg z = 2 := by
  simp [pg, hz, h]

theorem pairUp_wide {z : STerm} (hz : ¬ IsTower z) (j p q : ℕ) :
    ∃ t P, Exp t (.app (G j) z, .app (Z p q) z) P ∧ ∀ e ∈ P, Leaf e ∧ grade e < pg z := by
  have hN := Z_app_hl hz p q
  by_cases hh : HasHead z
  · obtain ⟨t, P, hP, hP'⟩ := (hl_sub_pair hN (.app (G j) z)).exp
    refine ⟨t, P, hP, fun e he => ?_⟩
    rw [pg_head hz hh]
    rcases hP' e he with h | ⟨h1, h2⟩
    · exact ⟨Or.inl h, by rw [grade_stable h]; omega⟩
    · refine ⟨Or.inr (Or.inl h1), ?_⟩
      rw [grade_pair h1, h2, pg_hl hN]; omega
  · obtain ⟨t, P, hP, hP'⟩ := (hl_sub_headless hh hN (G j)).exp
    refine ⟨t, P, hP, fun e he => ⟨Or.inl (hP' e he), ?_⟩⟩
    rw [pg_hl hh, grade_stable (hP' e he)]; omega

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def StP (St : Edge → Prop) : Prop := (∀ e : Edge, Stable e.1 → St e) ∧ ∀ m n z, St (Z m n, z)

def BS (St : Edge → Prop) (f : STerm) : Prop := ∀ y, ¬ IsTower y → Sub St (f, y)

variable {St : Edge → Prop}

theorem StP.hl1 (hS : StP St) {M : STerm} (hM : HL M) (f : STerm) : Sub St (f, M) :=
  (hl_sub_pair hM f).mono fun e h => h.elim (hS.1 e) fun ⟨⟨m, n, he⟩, h2⟩ => by
    obtain ⟨a, b⟩ := e
    simp only at he h2
    subst he h2
    exact hS.2 m n _

theorem StP.stop (hS : StP St) {f w : STerm} (h : Stable f) : Sub St (f, w) := .stop (hS.1 (f, w) h)

theorem carry (hS : StP St) {x y : STerm} (hx : ¬ Ready x) (hy : ¬ IsTower y) (c : STerm) :
    (Sub St (x, y) ∨ ¬ InP c) → Sub St (.app c x, y) := by
  have hxw := dull_wide hx
  induction c using rstep_wf.induction with
  | _ c ih =>
  intro hc0
  rcases edge_cases hS.1 hxw hy c with h | ⟨a, rfl, h⟩ | ⟨a, hc, h⟩ | ⟨a, hc, h⟩ | ⟨a, hc, h⟩
  · exact h
  · have h1 : Sub St (x, y) := hc0.resolve_right fun h => h (.un a)
    exact h h1 (hS.hl1 (hl_of_dull hx hy) _)
  · refine h (ih a (rstep_of (k := 0) hc) ?_) (hS.stop (hl_of_dull hx hy).stable)
    exact hc0.imp_right fun h ha => h (.up hc ha)
  · exact h (hS.stop (hl_of_dull hx (wide_app hxw)).stable)
      (hS.hl1 (HL.app (hl_of_dull hx (wide_app hxw)) y) _)
  · refine h ?_
    have hw : HL (.app x (.app a x)) := hl_of_dull hx (wide_app hxw)
    by_cases ha : IsTower a
    · obtain ⟨k, rfl⟩ := ha
      cases k with
      | zero =>
        exact .split (heval_lit x _) (hS.stop (hl_of_dull hx hy).stable) (hS.stop hw.stable)
      | succ k =>
        have hq := heval_tower k x (.app x (.app (tower (k + 1)) x))
        have hl := qseq_hl hw (hl_of_dull hx hw.wide)
        exact .split hq (hS.stop (HL.app (hl k) y).stable) (hS.stop (hl (k + 1)).stable)
    · exact hS.stop (hl3 ha hxw hw.wide).stable

theorem carry_B (hS : StP St) {x : STerm} (hx : ¬ Ready x) (hB : BS St x) (c : STerm) :
    BS St (.app c x) := fun y hy => carry hS hx hy c (Or.inl (hB y hy))

theorem dull_B_all (hS : StP St) {x : STerm} (hx : ¬ Ready x) (hB : BS St x) (f : STerm) :
    Sub St (f, x) :=
  escape hS.1 (fun m n => hS.2 m n x) fun _ a _ _ _ _ =>
    carry_B hS hx hB a _ (wide_app (dull_wide hx))

def Remote (t : STerm) : Prop := ∀ u, RayReach t u → ¬ IsTower u

theorem RSuf.trans {a b c : STerm} (h1 : RSuf a b) (h2 : RSuf b c) : RSuf a c := by
  induction h2 with
  | refl => exact h1
  | app _ ih => exact .app ih

theorem rsuf_step {z t y : STerm} (hz : RSuf z t) (hne : t ≠ z) (hs : RayStep y t) : RSuf z y := by
  cases hz with
  | refl => exact absurd rfl hne
  | @app p x hx =>
    obtain ⟨x', hx'⟩ := hs
    cases hx' with
    | unary _ => exact hx
    | jump _ hv =>
      obtain ⟨x0, q, he, hs0⟩ := jump_shape hv _ _ _ rfl
      injection he with _ e2
      subst e2
      exact hx.trans (.app hs0)

theorem ray_rsuf {z t : STerm} (hz : RSuf z t) {u : STerm} (hu : RayReach t u) :
    RSuf z u ∨ RayReach z u := by
  induction hu with
  | refl => exact Or.inl hz
  | @tail u u' _ hs ih =>
    rcases ih with h | h
    · by_cases hne : u = z
      · subst hne
        exact Or.inr (.single hs)
      · exact Or.inl (rsuf_step h hne hs)
    · exact Or.inr (.tail h hs)

theorem remote_app {z : STerm} (hz : Remote z) (f : STerm) : Remote (.app f z) := by
  intro u hu ht
  rcases ray_rsuf (.app .refl) hu with h | h
  · obtain ⟨k, rfl⟩ := ht
    exact hz z .refl (h.isTower k rfl)
  · exact hz u h ht

theorem ray_app_tower {x z t c : STerm} (hz : ¬ IsTower z) (ht : RayReach (.app x z) t)
    (hc : RayStep c t) (hct : IsTower c) : RayReach z t := by
  rcases ray_rsuf (.app .refl) ht with h | h
  · by_cases hne : t = z
    · subst hne; exact .refl
    · obtain ⟨k, rfl⟩ := hct
      exact absurd ((rsuf_step h hne hc).isTower k rfl) hz
  · exact h

theorem hl_noStep {t y : STerm} (h : HL t) : ¬ RayStep y t := fun ⟨_, hx⟩ => h ⟨_, hx⟩

theorem HL.remote {t : STerm} (h : HL t) : Remote t := by
  intro u hu
  rcases ReflTransGen.cases_head hu with rfl | ⟨c, hc, -⟩
  · exact h.wide
  · exact absurd hc (hl_noStep h)

theorem bin_not_tower {f a b : STerm} (h : HEval f (.app (.app .s a) b)) : ¬ IsTower f := by
  rintro ⟨k, rfl⟩
  cases k with
  | zero => cases heval_s_iff.1 h
  | succ k => exact stable_Sb _ a b h

theorem remote_step {t y : STerm} (hy : Remote y) (hs : RayStep y t) : Remote t := by
  intro u hu
  rcases ReflTransGen.cases_head hu with rfl | ⟨c, hc, hcu⟩
  · obtain ⟨a, ha⟩ := hs
    exact bin_not_tower ha
  · cases rayStep_det hc hs
    exact hy u hcu

def Phi (St : Edge → Prop) (x : STerm) : Prop :=
  ¬ IsTower x ∧ ∀ v, ¬ IsTower v → Remote (.app x v) ∧ BS St (.app x v)

theorem phi_dull (hS : StP St) {x : STerm} (hx : ¬ Ready x) : Phi St x :=
  ⟨dull_wide hx, fun _ hv => ⟨(hl_of_dull hx hv).remote, fun _ _ => hS.stop (hl_of_dull hx hv).stable⟩⟩

theorem dull_of_wide_head {f u b : STerm} (h : HEval f (.app (.app .s u) b)) (hu : ¬ IsTower u) :
    ¬ Ready f := by
  rintro (rfl | ⟨x', rfl⟩ | ⟨k, b', hk⟩)
  · cases heval_s_iff.1 h
  · exact stable_Sb x' u b h
  · obtain ⟨rfl, -⟩ := heval_bin_inj hk h
    exact hu ⟨k, rfl⟩

theorem phi_tower (hS : StP St) {f x : STerm} {k : ℕ} (hf : HEval f (.app (.app .s (tower k)) x))
    (hx : Phi St x) : Phi St f := by
  refine ⟨bin_not_tower hf, fun v hv => ?_⟩
  have hq := heval_tower_app (v := v) hf

  have hq1 : ¬ Ready (.app x v) ∧ Remote (.app x v) ∧ BS St (.app x v) :=
    ⟨dull_of_wide2 hx.1 hv, (hx.2 v hv).1, (hx.2 v hv).2⟩
  have hq2 : ¬ Ready (.app v (.app x v)) ∧ Remote (.app v (.app x v)) ∧ BS St (.app v (.app x v)) :=
    ⟨dull_of_wide2 hv (wide_app hv), remote_app hq1.2.1 v, carry_B hS hq1.1 hq1.2.2 v⟩
  have hqr : ∀ r, ¬ Ready (qseq v (.app x v) (r + 1)) ∧ Remote (qseq v (.app x v) (r + 1)) ∧
      BS St (qseq v (.app x v) (r + 1)) := by
    intro r
    obtain _ | _ | r := r
    · exact hq1
    · exact hq2
    · have hl : HL (qseq v (.app x v) (r + 3)) := by
        cases r with
        | zero =>
          show HL (.app (.app x v) (.app v (.app x v)))
          exact hl_of_dull hq1.1 (wide_app (wide_app hv))
        | succ r =>
          have e : qseq v (.app x v) (r + 4) =
              .app (qseq v (.app x v) (r + 2)) (qseq v (.app x v) (r + 3)) := rfl
          rw [e]
          exact hl_of_dull (not_ready_qseq hv r) (qseq_wide hv (r + 3))
      exact ⟨hl.dull, hl.remote, fun _ _ => hS.stop hl.stable⟩
  obtain ⟨h1, h2, h3⟩ := hqr k
  refine ⟨remote_step h2 ⟨_, hq⟩, fun y hy => .split hq ?_ (h3 y hy)⟩
  exact hS.hl1 (hl_of_dull h1 hy) _

theorem phi_back (hS : StP St) {f x : STerm} (hs : RayStep x f) (hx : Phi St x) : Phi St f := by
  obtain ⟨u, hu⟩ := hs
  by_cases hut : IsTower u
  · obtain ⟨k, rfl⟩ := hut
    exact phi_tower hS hu hx
  · exact phi_dull hS (dull_of_wide_head hu hut)

theorem phi_reach (hS : StP St) {f x : STerm} (hr : RayReach f x) (hx : Phi St x) : Phi St f := by
  induction hr using ReflTransGen.head_induction_on with
  | refl => exact hx
  | head hs _ ih => exact phi_back hS hs ih

theorem carry_phi (hS : StP St) {x y : STerm} (hx : Phi St x) (hy : ¬ IsTower y) (c : STerm) :
    (Sub St (x, y) ∨ ¬ InP c) → Sub St (.app c x, y) := by
  have hxw := hx.1
  induction c using rstep_wf.induction with
  | _ c ih =>
  intro hc0
  rcases edge_cases hS.1 hxw hy c with h | ⟨a, rfl, h⟩ | ⟨a, hc, h⟩ | ⟨a, hc, h⟩ | ⟨a, hc, h⟩
  · exact h
  · have h1 : Sub St (x, y) := hc0.resolve_right fun h => h (.un a)
    exact h h1 (dull_B_all hS (dull_of_wide2 hxw hy) (hx.2 y hy).2 _)
  · refine h (ih a (rstep_of (k := 0) hc) ?_) ((hx.2 y hy).2 _ (wide_app hy))
    exact hc0.imp_right fun h ha => h (.up hc ha)
  · exact h ((hx.2 _ (wide_app hxw)).2 y hy)
      (hS.hl1 (hl_of_dull (dull_of_wide2 hxw (wide_app hxw)) hy) _)
  · exact h (carry_B hS (dull_of_wide2 hxw (wide_app hxw)) (hx.2 _ (wide_app hxw)).2 _ y hy)

theorem remote_of_phi {x : STerm} (hx : Phi St x) (c : STerm) :
    ¬ InP c → Remote (.app c x) := by
  have hxw := hx.1
  induction c using rstep_wf.induction with
  | _ c ih =>
  intro hc
  by_cases hh : HasHead c
  swap
  · exact (HL.app hh x).remote
  obtain ⟨V, hV⟩ := hh
  rcases hV.isHead with rfl | ⟨a, rfl⟩ | ⟨u, b, rfl⟩
  · rw [heval_to_s hV]
    intro w hw
    rcases ReflTransGen.cases_head hw with rfl | ⟨c', hc', -⟩
    · exact fun ht => hxw (app_isTower ht)
    · obtain ⟨x', hx'⟩ := hc'
      exact (stable_Sb x x' c' hx').elim
  · exact absurd (by rw [heval_to_Sx hV a rfl]; exact .un a) hc
  · by_cases hut : IsTower u
    · obtain ⟨k, rfl⟩ := hut
      have hq := heval_tower_app (v := x) hV
      refine remote_step ?_ ⟨_, hq⟩
      obtain _ | _ | _ | k := k
      · exact ih b (rstep_of (k := 0) hV) fun hb => hc (.up hV hb)
      · exact (hx.2 _ (wide_app hxw)).1
      · exact remote_app (hx.2 _ (wide_app hxw)).1 _
      · have e : qseq x (.app b x) (k + 4) =
            .app (qseq x (.app b x) (k + 2)) (qseq x (.app b x) (k + 3)) := rfl
        show Remote (qseq x (.app b x) (k + 4))
        rw [e]
        exact (hl_of_dull (not_ready_qseq hxw k) (qseq_wide hxw (k + 3))).remote
    · exact (hl_of_dull (dull_of_wide_head hV hut) hxw).remote

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem stP_leaf : StP Leaf := ⟨fun _ h => Or.inl h, fun m n _ => Or.inr (Or.inl ⟨m, n, rfl⟩)⟩

theorem escape_neg {St : Edge → Prop} (hS : StP St) {f z : STerm} (h : ¬ Sub St (f, z)) :
    ∃ t a b, RayReach f t ∧ HEval t (.app (.app .s a) b) ∧ ¬ St (t, z) ∧
      ¬ Sub St (.app a z, .app b z) := by
  by_contra hc
  exact h (escape hS.1 (fun m n => hS.2 m n z) fun t a b h1 h2 h3 =>
    by_contra fun h4 => hc ⟨t, a, b, h1, h2, h3, h4⟩)

theorem Remote.wide {z : STerm} (h : Remote z) : ¬ IsTower z := h z .refl

theorem remote_Sz {z : STerm} (hz : ¬ IsTower z) : Remote (.app .s z) := by
  intro w hw
  rcases ReflTransGen.cases_head hw with rfl | ⟨c', hc', -⟩
  · exact fun ht => hz (app_isTower ht)
  · obtain ⟨x', hx'⟩ := hc'
    exact (stable_Sb z x' c' hx').elim

theorem not_ready_dull_app {b D : STerm} (hb : ¬ IsTower b) (hD : ¬ IsTower D) : ¬ Ready (.app b D) :=
  dull_of_wide2 hb hD

theorem lemK {g D : STerm} (hg : Remote g) (hD : ¬ Ready D)
    (h : ¬ Sub Leaf (g, D)) :
    ∃ t b, RayReach g t ∧ Marked t ∧ ¬ RayReach D t ∧ InP b ∧ ¬ IsTower b ∧
      ¬ Sub Leaf (D, .app b D) := by
  obtain ⟨t, a, b, hgt, ht, hnl, hab⟩ := escape_neg stP_leaf h
  have hbw : ¬ IsTower b := hg b (hgt.tail ⟨a, ht⟩)
  have hDw := dull_wide hD
  have hbDw : ¬ IsTower (.app b D) := wide_app hDw
  have h1 : InP a ∧ ¬ Sub Leaf (D, .app b D) := by
    by_contra hc
    refine hab (carry stP_leaf hD hbDw a ?_)
    by_cases ha : InP a
    · exact Or.inl (by_contra fun h' => hc ⟨ha, h'⟩)
    · exact Or.inr ha
  have hb : InP b := by
    obtain ⟨t'', a'', b'', -, -, -, hab''⟩ := escape_neg stP_leaf h1.2
    have hy : ¬ IsTower (.app b'' (.app b D)) := wide_app hbDw
    have h2 : ¬ Sub Leaf (.app b D, .app b'' (.app b D)) := fun hs =>
      hab'' (carry stP_leaf (not_ready_dull_app hbw hDw) hy a'' (Or.inl hs))
    by_contra hb
    exact h2 (carry stP_leaf hD hy b (Or.inr hb))
  refine ⟨t, b, hgt, ⟨a, b, ht, h1.1, hb⟩, fun hr => hnl (Or.inr (Or.inr ⟨⟨a, b, ht, h1.1, hb⟩, hr⟩)),
    hb, hbw, h1.2⟩

theorem subA_aux {g D : STerm} (hg : Remote g) (hDr : Remote D) (hD : ¬ Ready D) :
    Sub Leaf (g, D) := by
  by_contra h
  obtain ⟨_, b, -, -, -, hb, hbw, h2⟩ := lemK hg hD h
  obtain ⟨t', -, hDt', -, hnr, -, -, -⟩ :=
    lemK hDr (not_ready_dull_app hbw (dull_wide hD)) h2
  exact hnr ((hb.app_reach D).trans hDt')

theorem subA {z : STerm} (hz : Remote z) (f : STerm) : Sub Leaf (f, z) := by
  by_contra h
  obtain ⟨t, a, b, -, -, -, hab⟩ := escape_neg stP_leaf h
  obtain ⟨t', a', b', hat', ht', -, hab'⟩ := escape_neg stP_leaf hab
  have hbz : Remote (.app b z) := remote_app hz b
  have hb'w : ¬ IsTower b' := remote_app hz a b' (hat'.tail ⟨a', ht'⟩)
  exact hab' (subA_aux (remote_app hbz a') (remote_app hbz b')
    (not_ready_dull_app hb'w hbz.wide))

theorem phi_InP_app {x b : STerm} (hx : Phi Leaf x) (hb : InP b) : Phi Leaf (.app b x) := by
  by_cases hbw : IsTower b
  · obtain ⟨k, rfl⟩ := hbw
    cases k with
    | zero => exact absurd hb not_InP_s
    | succ k => exact phi_tower stP_leaf (heval_lit (tower k) x) hx
  · exact phi_dull stP_leaf (dull_of_wide2 hbw hx.1)

theorem lemB {f x : STerm} (hx : Phi Leaf x) (h : ¬ Sub Leaf (f, x)) :
    ∃ t b, RayReach f t ∧ ¬ RayReach x t ∧ InP b ∧ ¬ Sub Leaf (x, .app b x) := by
  obtain ⟨t, a, b, hft, ht, hnl, hab⟩ := escape_neg stP_leaf h
  have hbx : ¬ IsTower (.app b x) := wide_app hx.1
  have h1 : InP a ∧ ¬ Sub Leaf (x, .app b x) := by
    by_contra hc
    refine hab (carry_phi stP_leaf hx hbx a ?_)
    by_cases ha : InP a
    · exact Or.inl (by_contra fun h' => hc ⟨ha, h'⟩)
    · exact Or.inr ha
  have hb : InP b := by
    by_contra hb
    exact h1.2 (subA (remote_of_phi hx b hb) x)
  exact ⟨t, b, hft, fun hr => hnl (Or.inr (Or.inr ⟨⟨a, b, ht, h1.1, hb⟩, hr⟩)), hb, h1.2⟩

theorem subB {x : STerm} (hx : Phi Leaf x) (f : STerm) : Sub Leaf (f, x) := by
  by_contra h
  obtain ⟨_, b, -, -, hb, h2⟩ := lemB hx h
  obtain ⟨t', -, hxt', hnr, -, -⟩ := lemB (phi_InP_app hx hb) h2
  exact hnr ((hb.app_reach x).trans hxt')

theorem tall_InP (k : ℕ) : InP (tower (k + 1)) := .un _

theorem subC {z : STerm} (hz : ¬ IsTower z) (f : STerm) : Sub Leaf (f, z) := by
  by_contra h
  obtain ⟨t, x, b, -, -, -, hxb⟩ := escape_neg stP_leaf h

  by_cases hbw : IsTower b
  swap
  · exact hxb (subB (phi_dull stP_leaf (dull_of_wide2 hbw hz)) _)
  obtain ⟨k, rfl⟩ := hbw
  cases k with
  | zero => exact hxb (subA (remote_Sz hz) _)
  | succ k =>
  have hbz : ¬ IsTower (.app (tower (k + 1)) z) := wide_app hz
  obtain ⟨t', a, c, hxt', ht', hnl, hac⟩ := escape_neg stP_leaf hxb
  by_cases hcw : IsTower c
  swap
  · exact hac (subB (phi_dull stP_leaf (dull_of_wide2 hcw hbz)) _)
  obtain ⟨j, rfl⟩ := hcw
  cases j with
  | zero => exact hac (subA (remote_Sz hbz) _)
  | succ j =>
  have hzt : RayReach z t' := ray_app_tower hz hxt' ⟨a, ht'⟩ ⟨j + 1, rfl⟩
  by_cases haw : IsTower a
  swap
  · have hpz : Phi Leaf z := phi_reach stP_leaf hzt (phi_dull stP_leaf (dull_of_wide_head ht' haw))
    exact hxb (subB (phi_tower stP_leaf (heval_lit (tower k) z) hpz) _)
  obtain ⟨i, rfl⟩ := haw
  cases i with
  | zero => exact hac (.stop (Or.inl (stable_Sb _)))
  | succ i =>
    have hm : Marked t' := ⟨_, _, ht', tall_InP i, tall_InP j⟩
    exact hnl (Or.inr (Or.inr ⟨hm, ((tall_InP k).app_reach z).trans hzt⟩))

theorem tower_noStep {k : ℕ} {y : STerm} (h : RayStep y (tower k)) : False := by
  obtain ⟨x, hx⟩ := h
  exact bin_not_tower hx ⟨k, rfl⟩

theorem not_rsuf_s {k : ℕ} (h : RSuf (tower (k + 1)) .s) : False := by
  cases h

theorem subD_tall (k : ℕ) (f : STerm) : Sub Leaf (f, tower (k + 1)) := by
  by_contra h
  obtain ⟨t, a, b, -, -, -, hab⟩ := escape_neg stP_leaf h
  by_cases hb : b = .s
  swap
  · exact hab (subC (wide_app_left hb) _)
  subst hb
  obtain ⟨t', a', b', hat', ht', -, hab'⟩ := escape_neg stP_leaf hab
  by_cases hb' : b' = .s
  swap
  · exact hab' (subC (wide_app_left hb') _)
  subst hb'
  rcases ray_rsuf (.app .refl) hat' with hr | hr
  · have hne : t' ≠ tower (k + 1) := fun e => bin_not_tower ht' ⟨k + 1, e⟩
    exact not_rsuf_s (rsuf_step hr hne ⟨a', ht'⟩)
  · rcases ReflTransGen.cases_head hr with e | ⟨c, hc, -⟩
    · exact bin_not_tower ht' ⟨k + 1, e.symm⟩
    · exact tower_noStep hc

theorem subD (k : ℕ) (f : STerm) : Sub Leaf (f, tower k) := by
  cases k with
  | succ k => exact subD_tall k f
  | zero =>
    by_contra h
    obtain ⟨t, a, b, -, -, -, hab⟩ := escape_neg stP_leaf h
    by_cases hb : b = .s
    · subst hb
      exact hab (subD_tall 0 _)
    · exact hab (subC (wide_app_left hb) _)

theorem subdiv : HSubdiv := by
  rintro ⟨f, z⟩
  have hs : Sub Leaf (f, z) := by
    by_cases hz : IsTower z
    · obtain ⟨k, rfl⟩ := hz
      exact subD k f
    · exact subC hz f
  obtain ⟨t, P, hP, hP'⟩ := hs.exp
  exact ⟨t, P, hP, hP'⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def St1 (e : Edge) : Prop := Stable e.1 ∨ IsPairT e.1

theorem stP1 : StP St1 := ⟨fun _ h => Or.inl h, fun m n _ => Or.inr ⟨m, n, rfl⟩⟩

def Fin1 (v : STerm) : Prop := ∃ u, RayReach v u ∧ (u = .s ∨ ∃ b, u = .app .s b)

def NoFin (v : STerm) : Prop := ¬ Fin1 v

theorem Internal.ne_s {v : STerm} (h : Internal v) : v ≠ .s := fun e => h.1 (e ▸ .refl)

theorem Internal.wide {v : STerm} (h : Internal v) : ¬ IsTower v := by
  rintro ⟨k, rfl⟩
  cases k with
  | zero => exact h.ne_s rfl
  | succ k => exact h.2 (.un _)

theorem internal_app {a v : STerm} (hv : Internal v) (ha : a ≠ .s) : Internal (.app a v) := by
  refine ⟨fun hr => ?_, fun h => ?_⟩
  · rcases ray_rsuf (.app .refl : RSuf v (.app a v)) hr with h | h
    · cases h
      exact hv.ne_s rfl
    · exact hv.1 h
  · cases h with
    | un b => exact ha rfl
    | @up _ p hf hp =>
      rcases D_app_iff.1 ⟨p, hf⟩ with rfl | ⟨rfl, -⟩
      · obtain ⟨-, e⟩ := heval_bin_inj hf (heval_lit .s v)
        exact hv.2 (e ▸ hp)
      · exact hv.ne_s rfl

def Pr (t : STerm) : Prop := ∃ u v, t = .app u v ∧ Internal u ∧ Internal v

theorem pi_step {t V : STerm} (h : HEval t V) : ∀ u v x y, t = .app u v →
    V = .app (.app .s x) y → Internal u → Internal v → Pr y := by
  induction h with
  | s => intro u v x y ht; cases ht
  | nullary _ _ => intro u v x y _ hV; cases hV
  | unary hf _ =>
    intro u v x y ht _ hu _
    injection ht with h1 _
    subst h1
    exact absurd (by rw [heval_to_Sx hf _ rfl]; exact .un _) hu.2
  | @jump f a b z V' hf hj _ ihj =>
    intro u v x y ht hV hu hv
    injection ht with h1 h2
    subst h1 h2
    have hbc : Cold b := fun hr => hu.1 (.head ⟨a, hf⟩ hr)
    have hbs : b ≠ .s := fun e => hbc (e ▸ .refl)
    by_cases ha : a = .s
    · subst ha
      have := HEval.deterministic hj (heval_lit z (.app b z))
      rw [hV] at this
      injection this with _ e
      subst e
      exact ⟨b, z, rfl, ⟨hbc, fun hb => hu.2 (.up hf hb)⟩, hv⟩
    · exact ihj _ _ x y rfl hV (internal_app hv ha) (internal_app hv hbs)

theorem pr_ray {t w : STerm} (ht : Pr t) (hw : RayReach t w) : Pr w := by
  induction hw with
  | refl => exact ht
  | tail _ hs ih =>
    obtain ⟨u, v, rfl, hu, hv⟩ := ih
    obtain ⟨x, hx⟩ := hs
    exact pi_step hx u v x _ rfl rfl hu hv

theorem pr_not_fin {w : STerm} (h : Pr w) : ¬ (w = .s ∨ ∃ b, w = .app .s b) := by
  obtain ⟨u, v, rfl, hu, -⟩ := h
  rintro (h | ⟨b, h⟩)
  · cases h
  · injection h with h1 _
    exact hu.ne_s h1

theorem nofin_of_pr {t : STerm} (h : Pr t) : NoFin t :=
  fun ⟨_, hw, hf⟩ => pr_not_fin (pr_ray h hw) hf

theorem nofin_prod {u v : STerm} (hu : Internal u) (hv : Internal v) : NoFin (.app u v) :=
  nofin_of_pr ⟨u, v, rfl, hu, hv⟩

theorem nofin_wide {b : STerm} (h : NoFin b) : ¬ IsTower b := by
  rintro ⟨k, rfl⟩
  cases k with
  | zero => exact h ⟨_, .refl, Or.inl rfl⟩
  | succ k => exact h ⟨_, .refl, Or.inr ⟨_, rfl⟩⟩

theorem nofin_notP {b : STerm} (h : NoFin b) : ¬ InP b := fun hb => by
  obtain ⟨c, hc⟩ := hb.reach_unary
  exact h ⟨_, hc, Or.inr ⟨c, rfl⟩⟩

theorem conseq1 {x f : STerm} (hx : Phi St1 x) (hf : NoFin f) : Sub St1 (f, x) := by
  by_contra h
  obtain ⟨t, a, b, hft, ht, -, hab⟩ := escape_neg stP1 h
  have hb : NoFin b := fun ⟨u, hbu, hu⟩ => hf ⟨u, hft.trans (.head ⟨a, ht⟩ hbu), hu⟩
  have hB : BS St1 (.app b x) := fun y hy => carry_phi stP1 hx hy b (Or.inr (nofin_notP hb))
  exact hab (dull_B_all stP1 (dull_of_wide2 (nofin_wide hb) hx.1) hB _)

theorem conseq2 {x f : STerm} (hx : ¬ Ready x) (hxf : NoFin x) (hf : Cold f) : Sub St1 (f, x) := by
  by_contra h
  obtain ⟨t, a, b, hft, ht, -, hab⟩ := escape_neg stP1 h
  have hbs : b ≠ .s := fun e => hf (e ▸ hft.tail ⟨a, ht⟩)
  have hphi : Phi St1 (.app b x) := by
    by_cases hbw : IsTower b
    · obtain ⟨k, rfl⟩ := hbw
      cases k with
      | zero => exact absurd rfl hbs
      | succ k => exact phi_tower stP1 (heval_lit (tower k) x) (phi_dull stP1 hx)
    · exact phi_dull stP1 (dull_of_wide2 hbw (dull_wide hx))
  exact hab (carry stP1 hx (wide_app (dull_wide hx)) a (Or.inl (conseq1 hphi hxf)))

theorem St1.leaf {e : Edge} (h : St1 e) : Leaf e ∧ grade e < 4 := by
  rcases h with h | h
  · exact ⟨Or.inl h, by rw [grade_stable h]; omega⟩
  · exact ⟨Or.inr (Or.inl h), by rw [grade_pair h]; have := pg_bounds e.2; omega⟩

theorem side : HSide := by
  intro u v w hv hw
  have hs : Sub St1 (.app u w, .app v w) := by
    by_cases hu : u = .s
    · subst hu
      exact .stop (Or.inl (stable_Sb w))
    · exact conseq2 (dull_of_wide2 hv.wide hw.wide) (nofin_prod hv hw) (internal_app hw hu).1
  obtain ⟨t, P, hP, hP'⟩ := hs.exp
  exact ⟨t, P, hP, fun e he => (hP' e he).leaf⟩

def St1w (e : Edge) : Prop := Stable e.1 ∨ (IsPairT e.1 ∧ ¬ IsTower e.2)

theorem sub_wide_base {f z : STerm} (h : Sub St1 (f, z)) (hz : ¬ IsTower z) : Sub St1w (f, z) := by
  generalize he : (f, z) = e at h
  induction h generalizing f z with
  | stop h1 =>
    subst he
    rcases h1 with h1 | h1
    · exact .stop (Or.inl h1)
    · exact .stop (Or.inr ⟨h1, hz⟩)
  | split hf _ _ ih1 ih2 =>
    injection he with e1 e2
    subst e1 e2
    exact .split hf (ih1 (wide_app hz) rfl) (ih2 hz rfl)

theorem G_ne_T2 (n : ℕ) : G n ≠ T2 := by cases n <;> simp [G, T2]

theorem Z_ne_s (m n : ℕ) : Z m n ≠ .s := by simp [Z]

theorem Z_ne_T2 (m n : ℕ) : Z m n ≠ T2 := by
  intro h
  injection h with h1 _
  exact G_ne_s m h1

theorem notD_Z (m n : ℕ) : ¬ D (Z m n) := by
  rintro ⟨b, hb⟩
  obtain ⟨e, -⟩ := heval_bin_inj (heval_Zs (m, n)) hb
  exact G_ne_s _ e

theorem notReady_Z_tower {z : STerm} (hz : IsTower z) (p q : ℕ) : ¬ Ready (.app (Z p q) z) := by
  rw [ready_app_tower_iff hz]
  rintro (h | h | ⟨p', h, -⟩)
  · exact wide_app_left (G_ne_s p) h
  · exact notD_Z p q h
  · have := heval_SpS_iff.1 h
    injection this with _ h2
    exact G_ne_s q h2

theorem pg_tower {z : STerm} (hz : IsTower z) : pg z = 3 := by simp [pg, hz]

theorem pairUp_of {z : STerm} (hz : IsTower z) (j p q : ℕ) (hc : Cold (.app (G j) z))
    (hn : NoFin (.app (Z p q) z)) :
    ∃ t P, Exp t (.app (G j) z, .app (Z p q) z) P ∧ ∀ e ∈ P, Leaf e ∧ grade e < pg z := by
  have hs := sub_wide_base (conseq2 (notReady_Z_tower hz p q) hn hc)
    (wide_app_left (Z_ne_s p q))
  obtain ⟨t, P, hP, hP'⟩ := hs.exp
  refine ⟨t, P, hP, fun e he => ?_⟩
  rw [pg_tower hz]
  rcases hP' e he with h | ⟨h1, h2⟩
  · exact ⟨Or.inl h, by rw [grade_stable h]; omega⟩
  · refine ⟨Or.inr (Or.inl h1), ?_⟩
    rw [grade_pair h1]
    unfold pg
    split_ifs <;> omega

theorem rsuf_cold {k : ℕ} {t : STerm} (h : RSuf (tower (k + 1)) t) : Cold t := by
  intro hr
  rcases ray_rsuf h hr with h' | h'
  · exact not_rsuf_s h'
  · rcases ReflTransGen.cases_head h' with e | ⟨c, hc, -⟩
    · cases e
    · exact tower_noStep hc

theorem InP.cases' {t : STerm} (h : InP t) :
    (∃ b, t = .app .s b) ∨ ∃ p, HEval t (.app (.app .s .s) p) ∧ InP p := by
  cases h with
  | un b => exact Or.inl ⟨b, rfl⟩
  | up hf hp => exact Or.inr ⟨_, hf, hp⟩

theorem internal_G_tall (k a : ℕ) : Internal (.app (G a) (tower (k + 1))) := by
  refine ⟨rsuf_cold (.app .refl), fun h => ?_⟩
  rcases h.cases' with ⟨b, h⟩ | ⟨p, hf, -⟩
  · injection h with h1 _
    exact G_ne_s a h1
  · rcases D_app_iff.1 ⟨p, hf⟩ with h | ⟨h, -⟩
    · exact G_ne_T2 a h
    · cases h

theorem internal_Z_tall (k : ℕ) (s : ℕ × ℕ) : Internal (.app (Zs s) (tower (k + 1))) := by
  refine ⟨rsuf_cold (.app .refl), fun h => ?_⟩
  rcases h.cases' with ⟨b, h⟩ | ⟨p, hf, -⟩
  · injection h with h1 _
    exact Z_ne_s s.1 s.2 h1
  · rcases D_app_iff.1 ⟨p, hf⟩ with h | ⟨h, -⟩
    · exact Z_ne_T2 s.1 s.2 h
    · cases h

theorem nofin_Z_tall (k p q : ℕ) : NoFin (.app (Z p q) (tower (k + 1))) := by
  rintro ⟨w, hw, hfin⟩
  rcases ReflTransGen.cases_head hw with rfl | ⟨y, ⟨x, hx⟩, hyw⟩
  · rcases hfin with h | ⟨b, h⟩
    · cases h
    · injection h with h1 _
      exact Z_ne_s p q h1
  · rw [show Z p q = Zs (p, q) from rfl, jump_iff (heval_Zs (p, q))] at hx
    have hy := pi_step hx _ _ x y rfl rfl (internal_G_tall k _) (internal_Z_tall k _)
    exact pr_not_fin (pr_ray hy hyw) hfin

theorem heval_G0S : HEval (.app (G 0) .s) (.app (.app .s (.app T2 .s)) (.app .s (.app T2 .s))) :=
  .jump (heval_lit T2 T2) (.jump (heval_lit .s .s) (heval_lit _ _))

theorem heval_GsS (a : ℕ) : HEval (.app (G (a + 1)) .s) (.app (.app .s .s) (.app (G a) .s)) :=
  .jump (heval_lit .s (G a)) (heval_lit .s _)

def InW (w : STerm) : Prop := ∃ s : ℕ × ℕ, w = .app (Zs s) .s

theorem InW.wide {w : STerm} (h : InW w) : ¬ IsTower w := by
  obtain ⟨s, rfl⟩ := h
  exact wide_app_left (Z_ne_s s.1 s.2)

theorem InW.dull {w : STerm} (h : InW w) (v : STerm) : ¬ Ready (.app w v) := by
  by_cases hv : IsTower v
  · rw [ready_app_tower_iff hv]
    obtain ⟨s, rfl⟩ := h
    rintro (h | h | ⟨p', h, -⟩)
    · exact wide_app_left (Z_ne_s s.1 s.2) h
    · rcases D_app_iff.1 h with h | ⟨-, h⟩
      · exact Z_ne_T2 s.1 s.2 h
      · exact notD_Z s.1 s.2 h
    · have := heval_SpS_iff.1 h
      injection this with h1 _
      injection h1 with h3 _
      exact G_ne_s _ h3
  · exact dull_of_wide2 h.wide hv

theorem hl_G0S {w : STerm} (hw : InW w) : HL (.app (.app (G 0) .s) w) := by
  rintro ⟨V, hV⟩
  rw [jump_iff heval_G0S] at hV
  have hT : HEval (.app (.app T2 .s) w) (.app (.app .s w) (.app .s w)) :=
    .jump (heval_lit .s .s) (heval_lit _ _)
  rw [jump_iff hT] at hV
  exact hl_of_dull (hw.dull _) (wide_app_left (by simp)) ⟨V, hV⟩

theorem heval_GsSw (a : ℕ) (w : STerm) :
    HEval (.app (.app (G (a + 1)) .s) w) (.app (.app .s w) (.app (.app (G a) .s) w)) :=
  .jump (heval_GsS a) (heval_lit w _)

def J (t : STerm) : Prop :=
  InW t ∨ ∃ a w, t = .app (.app (G a) .s) w ∧ InW w

theorem J_step {t y : STerm} (ht : J t) (hs : RayStep y t) : J y := by
  obtain ⟨x, hx⟩ := hs
  have key : ∀ a w, InW w → HEval (.app (.app (G a) .s) w) (.app (.app .s x) y) → J y := by
    intro a w hw h
    cases a with
    | zero => exact (hl_G0S hw ⟨_, h⟩).elim
    | succ a =>
      obtain ⟨-, e⟩ := heval_bin_inj h (heval_GsSw a w)
      exact Or.inr ⟨a, w, e, hw⟩
  rcases ht with ⟨s, rfl⟩ | ⟨a, w, rfl, hw⟩
  · rw [jump_iff (heval_Zs s)] at hx
    exact key _ _ ⟨_, rfl⟩ hx
  · exact key a w hw hx

theorem J_not_fin {t : STerm} (h : J t) : ¬ (t = .s ∨ ∃ b, t = .app .s b) := by
  rintro (e | ⟨b, e⟩)
  · rcases h with ⟨s, rfl⟩ | ⟨a, w, rfl, -⟩ <;> cases e
  · rcases h with ⟨s, rfl⟩ | ⟨a, w, rfl, -⟩
    · injection e with e1 _
      exact Z_ne_s s.1 s.2 e1
    · injection e with e1 _
      cases e1

theorem nofin_Z_S (p q : ℕ) : NoFin (.app (Z p q) .s) := by
  rintro ⟨w, hw, hfin⟩
  have : J w := by
    have h0 : J (.app (Z p q) .s) := Or.inl ⟨(p, q), rfl⟩
    clear hfin
    induction hw with
    | refl => exact h0
    | tail _ hs ih => exact J_step ih hs
  exact J_not_fin this hfin

theorem cold_G_S (j : ℕ) : Cold (.app (G j) .s) := by
  have hK : ∀ t, RayReach (.app (G j) .s) t → (∃ a, t = .app (G a) .s) ∨ t = .app .s (.app T2 .s) := by
    intro t ht
    induction ht with
    | refl => exact Or.inl ⟨j, rfl⟩
    | @tail u y _ hs ih =>
      obtain ⟨x, hx⟩ := hs
      rcases ih with ⟨a, rfl⟩ | rfl
      · cases a with
        | zero =>
          obtain ⟨-, e⟩ := heval_bin_inj hx heval_G0S
          exact Or.inr e
        | succ a =>
          obtain ⟨-, e⟩ := heval_bin_inj hx (heval_GsS a)
          exact Or.inl ⟨a, e⟩
      · exact (stable_Sb _ x y hx).elim
  intro hr
  rcases hK _ hr with ⟨a, h⟩ | h <;> cases h

theorem pairUp : HPairUp := by
  intro z j p q
  by_cases hz : IsTower z
  · obtain ⟨k, rfl⟩ := hz
    cases k with
    | zero => exact pairUp_of ⟨0, rfl⟩ j p q (cold_G_S j) (nofin_Z_S p q)
    | succ k =>
      exact pairUp_of ⟨k + 1, rfl⟩ j p q (internal_G_tall k j).1 (nofin_Z_tall k p q)
  · exact pairUp_wide hz j p q

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem cnt_cons_ne {k : ℕ} {e : Edge} (L : List Edge) (h : grade e ≠ k) :
    cnt k (e :: L) = cnt k L := by
  rw [cnt_cons]; simp [h]

theorem pp (H2 : HPairUp) {m n m' n' : ℕ} {z w : STerm} {C D : List Edge}
    (hC : ∀ e ∈ C, Leaf e) (hD : ∀ e ∈ D, Leaf e)
    (ih : ∀ s', LexR (mu s') (mu ((Z m n, z) :: C, (Z m' n', w) :: D)) → Leafs s' → WF s') :
    WF ((Z m n, z) :: C, (Z m' n', w) :: D) := by
  obtain ⟨d1, h1⟩ := Z_reach m n (max n n') (le_max_left _ _)
  obtain ⟨d2, h2⟩ := Z_reach m' n' (max n n') (le_max_right _ _)
  obtain ⟨t1, P1, S1, hP1, hP1r, hS1⟩ := exp_Z z d1 (m, n)
  obtain ⟨t2, P2, S2, hP2, hP2r, hS2⟩ := exp_Z w d2 (m', n')
  have e1 : Zs (zstep^[d1] (m, n)) = Z 0 (max n n') := RayN.det (rayN_Zs d1 (m, n)) h1
  have e2 : Zs (zstep^[d2] (m', n')) = Z 0 (max n n') := RayN.det (rayN_Zs d2 (m', n')) h2
  rw [e1] at hP1r
  rw [e2] at hP2r
  have hS1' : ∀ e ∈ S1, ∃ t P, Exp t e P ∧ ∀ e' ∈ P, Leaf e' ∧ grade e' < pg z := by
    intro e he
    obtain ⟨i, p, q, rfl⟩ := hS1 e he
    exact H2 z i p q
  have hS2' : ∀ e ∈ S2, ∃ t P, Exp t e P ∧ ∀ e' ∈ P, Leaf e' ∧ grade e' < pg w := by
    intro e he
    obtain ⟨i, p, q, rfl⟩ := hS2 e he
    exact H2 w i p q
  obtain ⟨L1, hL1, hl1⟩ := refine_list _ S1 hS1' [] C
  obtain ⟨L2, hL2, hl2⟩ := refine_list _ S2 hS2' [] D
  simp only [List.nil_append] at hL1 hL2
  have g1 : WF ((Zs (m, n), z) :: C, (Zs (m', n'), w) :: D) := by
    refine WF_of_exp_left (A := []) (C := C) hP1 ?_
    refine WF_of_exp_right (A := []) (C := D) hP2 ?_
    rw [List.nil_append, List.nil_append, hP1r, hP2r]
    simp only [List.cons_append]
    refine Acc.intro _ fun t ht => ?_
    cases ht with
    | splitL _ h _ _ => exact absurd (BT.refl _) h
    | splitR _ h _ _ => exact absurd (BT.refl _) h
    | ok _ _ _ =>
      refine WF_of_star_left hL1 (WF_of_star_right hL2 ?_)
      refine ih (L1 ++ C, L2 ++ D) ?_ ⟨?_, ?_⟩
      · have kz : ∀ k, cnt k ((Z m n, z) :: C) = cnt k C + if pg z = k then 1 else 0 := fun k => by
          rw [cnt_cons, grade_pair (e := (Z m n, z)) ⟨m, n, rfl⟩]
        have kw : ∀ k, cnt k ((Z m' n', w) :: D) = cnt k D + if pg w = k then 1 else 0 := fun k => by
          rw [cnt_cons, grade_pair (e := (Z m' n', w)) ⟨m', n', rfl⟩]
        have b1 := pg_bounds z
        have b2 := pg_bounds w
        have z4 := cnt_zero (fun e he => (hl1 e he).2) (show pg z ≤ 4 by omega)
        have z3 := cnt_zero (fun e he => (hl1 e he).2) (show pg z ≤ 3 by omega)
        have w4 := cnt_zero (fun e he => (hl2 e he).2) (show pg w ≤ 4 by omega)
        have w3 := cnt_zero (fun e he => (hl2 e he).2) (show pg w ≤ 3 by omega)
        have z2 : 3 ≤ pg z ∨ cnt 2 L1 = 0 := by
          by_cases h : pg z ≤ 2
          · exact Or.inr (cnt_zero (fun e he => (hl1 e he).2) h)
          · omega
        have w2 : 3 ≤ pg w ∨ cnt 2 L2 = 0 := by
          by_cases h : pg w ≤ 2
          · exact Or.inr (cnt_zero (fun e he => (hl2 e he).2) h)
          · omega
        have z1 : 2 ≤ pg z ∨ cnt 1 L1 = 0 := by
          by_cases h : pg z ≤ 1
          · exact Or.inr (cnt_zero (fun e he => (hl1 e he).2) h)
          · omega
        have w1 : 2 ≤ pg w ∨ cnt 1 L2 = 0 := by
          by_cases h : pg w ≤ 1
          · exact Or.inr (cnt_zero (fun e he => (hl2 e he).2) h)
          · omega
        show LexR (mu (L1 ++ C, L2 ++ D)) (mu ((Z m n, z) :: C, (Z m' n', w) :: D))
        simp only [mu, cnt_append, kz, kw, List.length_append, List.length_cons]
        apply lexR_of
        split_ifs <;> omega
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact (hl1 e he).1
        · exact hC e he
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact (hl2 e he).1
        · exact hD e he
  exact g1

theorem wf_leaves (H2 : HPairUp) (H3 : HSide) (H4 : HNoUnary) : ∀ s : S2, Leafs s → WF s := by
  intro s
  refine WellFounded.induction (C := fun s => Leafs s → WF s) (InvImage.wf mu lexR_wf) s ?_
  intro s ih hs
  obtain ⟨B1, B2⟩ := s
  obtain ⟨h1, h2⟩ := hs
  cases B1 with
  | nil => exact WF_nilL _
  | cons e1 C =>
    cases B2 with
    | nil => exact WF_nilR _
    | cons e2 D =>
      obtain ⟨f, z⟩ := e1
      obtain ⟨g, w⟩ := e2
      have hC : ∀ e ∈ C, Leaf e := fun e h => h1 e (List.mem_cons_of_mem _ h)
      have hD : ∀ e ∈ D, Leaf e := fun e h => h2 e (List.mem_cons_of_mem _ h)
      have IHK : ∀ s' : S2, Leafs s' →
          cnt 4 s'.1 + cnt 4 s'.2 < cnt 4 ((f, z) :: C) + cnt 4 ((g, w) :: D) → WF s' := by
        intro s' hs' hlt
        refine ih s' ?_ hs'
        show LexR (mu s') (mu _)
        simp only [mu]
        apply lexR_of
        exact Or.inl hlt
      rcases h1 _ List.mem_cons_self with hf | ⟨m, n, hf⟩ | hf
      rotate_left 2
      · exact rs H3 H4 _ IHK _ ((g, w) :: D) le_rfl f z C hf hC h2 le_rfl
      all_goals
        rcases h2 _ List.mem_cons_self with hg | ⟨m', n', hg⟩ | hg
        rotate_left 2
        · refine WF.swap' (rs H3 H4 _ ?_ _ ((f, z) :: C) le_rfl g w D hg hD h1 le_rfl)
          intro s' hs' hlt
          exact IHK s' hs' (by omega)
      ·
        refine WF_stable hf hg fun _ _ => ih (C, D) ?_ ⟨hC, hD⟩
        have hf0 := grade_stable (e := (f, z)) hf
        have hg0 := grade_stable (e := (g, w)) hg
        show LexR (mu (C, D)) (mu ((f, z) :: C, (g, w) :: D))
        simp only [mu, List.length_cons, cnt_cons, hf0, hg0]
        apply lexR_of
        split_ifs <;> omega
      · simp only at hg
        subst hg
        exact WF_type fun h => Z_not_rayFin m' n' (h.1 (stable_rayFin hf))
      · simp only at hf
        subst hf
        exact WF_type fun h => Z_not_rayFin m n (h.2 (stable_rayFin hg))
      · simp only at hf hg
        subst hf hg
        exact pp H2 hC hD ih

theorem halts_init (H1 : HSubdiv) (H2 : HPairUp) (H3 : HSide) (H4 : HNoUnary) (a b : STerm) :
    Halts (initB a) (initB b) := by
  obtain ⟨L1, hL1, hl1⟩ := refine_list Leaf (initB a) (fun e _ => H1 e) [] []
  obtain ⟨L2, hL2, hl2⟩ := refine_list Leaf (initB b) (fun e _ => H1 e) [] []
  simp only [List.nil_append, List.append_nil] at hL1 hL2
  exact halts_of_WF (WF_of_star_left hL1 (WF_of_star_right hL2 (wf_leaves H2 H3 H4 (L1, L2) ⟨hl1, hl2⟩)))

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

inductive Chain : STerm → Prop
  | base (h d : ℕ) : Chain (.app (.app .s (tower (h + 1))) (tower (d + 1)))
  | pre (h : ℕ) {p : STerm} : Chain p → Chain (.app (.app .s (tower h)) p)

inductive Pres : STerm → Prop
  | hl {t : STerm} : HL t → Pres t
  | s : Pres .s
  | un {x : STerm} : Pres x → Pres (.app .s x)
  | bin {x y : STerm} : Pres x → Pres y → Pres (.app (.app .s x) y)
  | chp {p q : STerm} : Chain p → Chain q → Pres (.app p q)
  | zs (m n : ℕ) : Pres (.app (Z m n) .s)

def HForest : Prop := ∀ t : STerm, ∃ p, Pres p ∧ BT t p

def UStep (x' x : STerm) : Prop := RayReach x (.app .s x')

theorem ustep_transport {x p x' : STerm} (h : BT x p) (hu : UStep x' x) :
    ∃ p', UStep p' p ∧ BT x' p' := by
  obtain ⟨k, hk⟩ := rayReach_iff.1 hu
  obtain ⟨u, hu', hbu⟩ := BT_rayN h hk
  obtain ⟨p', hp', hxp⟩ := BT_un hbu (heval_Sb x')
  rw [heval_to_Sx hp' p' rfl] at hu'
  exact ⟨p', rayReach_iff.2 ⟨k, hu'⟩, hxp⟩

theorem acc_bt {p : STerm} (hp : Acc UStep p) : ∀ {x : STerm}, BT x p → Acc UStep x := by
  induction hp with
  | intro p _ ih =>
  intro x hx
  refine Acc.intro _ fun x' hx' => ?_
  obtain ⟨p', hp', hxp⟩ := ustep_transport hx hx'
  exact ih p' hp' hxp

theorem chain_notP {p : STerm} (h : Chain p) : ¬ InP p := by
  induction h with
  | base h d =>
    intro hp
    rcases hp.cases' with ⟨b, e⟩ | ⟨p', hf, -⟩
    · injection e with e1 _
      cases e1
    · obtain ⟨e, -⟩ := heval_bin_inj (heval_lit _ _) hf
      cases e
  | pre h hc ih =>
    intro hp
    rcases hp.cases' with ⟨b, e⟩ | ⟨p', hf, hp'⟩
    · injection e with e1 _
      cases e1
    · obtain ⟨-, e⟩ := heval_bin_inj (heval_lit _ _) hf
      exact ih (e ▸ hp')

theorem chain_cold {p : STerm} (h : Chain p) : Cold p := by
  induction h with
  | base h d =>
    intro hr
    rcases ReflTransGen.cases_head hr with e | ⟨c, hc, hcs⟩
    · cases e
    · obtain ⟨x, hx⟩ := hc
      obtain ⟨-, e⟩ := heval_bin_inj hx (heval_lit _ _)
      subst e
      rcases ReflTransGen.cases_head hcs with e | ⟨c', hc', -⟩
      · cases e
      · exact tower_noStep hc'
  | pre h hc ih =>
    intro hr
    rcases ReflTransGen.cases_head hr with e | ⟨c, hc', hcs⟩
    · cases e
    · obtain ⟨x, hx⟩ := hc'
      obtain ⟨-, e⟩ := heval_bin_inj hx (heval_lit _ _)
      subst e
      exact ih hcs

theorem chain_internal {p : STerm} (h : Chain p) : Internal p := ⟨chain_cold h, chain_notP h⟩

theorem nofin_not_ustep {t x' : STerm} (h : NoFin t) : ¬ UStep x' t :=
  fun hu => h ⟨_, hu, Or.inr ⟨x', rfl⟩⟩

theorem not_ustep_hl {t x' : STerm} (h : HL t) : ¬ UStep x' t := by
  intro hu
  rcases ReflTransGen.cases_head hu with e | ⟨c, hc, -⟩
  · exact h (e ▸ ⟨_, heval_Sb x'⟩)
  · exact hl_noStep h hc

theorem pres_acc {p : STerm} (h : Pres p) : Acc UStep p := by
  induction h with
  | hl h => exact Acc.intro _ fun _ hu => absurd hu (not_ustep_hl h)
  | s => exact Acc.intro _ fun _ hu => by cases s_reach hu
  | @un x _ ih =>
    refine Acc.intro _ fun x' hu => ?_
    rcases ReflTransGen.cases_head hu with e | ⟨c, hc, -⟩
    · injection e with _ e2
      exact e2 ▸ ih
    · obtain ⟨x0, hx0⟩ := hc
      exact (stable_Sb x x0 c hx0).elim
  | @bin x y _ _ _ ihy =>
    refine Acc.intro _ fun x' hu => ?_
    rcases ReflTransGen.cases_head hu with e | ⟨c, hc, hcs⟩
    · injection e with e1 _
      cases e1
    · obtain ⟨x0, hx0⟩ := hc
      obtain ⟨-, e⟩ := heval_bin_inj hx0 (heval_lit x y)
      subst e
      exact ihy.inv hcs
  | chp hp hq =>
    exact Acc.intro _ fun _ hu =>
      absurd hu (nofin_not_ustep (nofin_prod (chain_internal hp) (chain_internal hq)))
  | zs m n => exact Acc.intro _ fun _ hu => absurd hu (nofin_not_ustep (nofin_Z_S m n))

theorem noUnary_of_forest (HF : HForest) : HNoUnary := by
  intro z b hzb hbt
  obtain ⟨p, hp, hzp⟩ := HF z
  have hacc : Acc UStep z := acc_bt (pres_acc hp) hzp
  have key : ∀ z, Acc UStep z → ∀ b, UStep b z → BT z b → False := by
    intro z hz
    induction hz with
    | intro z _ ih =>
    intro b hb hzb
    obtain ⟨b2, hb2, hbb⟩ := ustep_transport hzb hb
    exact ih b hb b2 hb2 hbb
  exact key z hacc b hzb hbt

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def Fp (t : STerm) : Prop := ∃ p, Pres p ∧ Conv t p

theorem Fp.of_pres {p : STerm} (h : Pres p) : Fp p := ⟨p, h, Conv.refl p⟩

theorem Fp.bt {t t' : STerm} (h : Conv t t') (h' : Fp t') : Fp t := by
  obtain ⟨p, hp, hb⟩ := h'
  exact ⟨p, hp, h.trans hb⟩

theorem Fp.hl {t : STerm} (h : HL t) : Fp t := .of_pres (.hl h)

theorem Fp.S {z : STerm} (h : Fp z) : Fp (.app .s z) := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨_, .un hp, conv_app (Conv.refl _) hb⟩

theorem Fp.Sxy {x y : STerm} (hx : Fp x) (hy : Fp y) : Fp (.app (.app .s x) y) := by
  obtain ⟨p, hp, hb⟩ := hx
  obtain ⟨q, hq, hb'⟩ := hy
  exact ⟨_, .bin hp hq, conv_app (conv_app (Conv.refl _) hb) hb'⟩

theorem Fp.heval {t V : STerm} (h : HEval t V) (hV : Fp V) : Fp t :=
  hV.bt ((conv_of_reflTransGen h.redStar))

theorem Fp.app {g z g' z' : STerm} (hg : Conv g g') (hz : Conv z z') (h : Fp (.app g' z')) :
    Fp (.app g z) := h.bt (conv_app hg hz)

theorem pres_tower : ∀ k, Pres (tower k)
  | 0 => .s
  | k + 1 => .un (pres_tower k)

theorem Chain.wide {p : STerm} (h : Chain p) : ¬ IsTower p := by
  cases h with
  | base => exact wide_app_left (by simp)
  | pre => exact wide_app_left (by simp)

theorem Pres.dull_cases {g : STerm} (hg : Pres g) :
    (∀ z, ¬ IsTower z → Fp (.app g z)) ∨ (∃ x, g = .app .s x ∧ Pres x) ∨ g = .s ∨
      ∃ x y, g = .app (.app .s x) y ∧ Pres x ∧ Pres y := by
  cases hg with
  | hl h => exact Or.inl fun z _ => .hl (HL.app h z)
  | s => exact Or.inr (Or.inr (Or.inl rfl))
  | un hx => exact Or.inr (Or.inl ⟨_, rfl, hx⟩)
  | bin hx hy => exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, hx, hy⟩))
  | chp hp hq => exact Or.inl fun z hz => .hl (hl_of_dull (dull_of_wide2 hp.wide hq.wide) hz)
  | zs m n => exact Or.inl fun z hz => .hl (hl_of_dull (notReady_Z_tower ⟨0, rfl⟩ m n) hz)

theorem qF {z b : STerm} (hz : ¬ IsTower z) (h1 : Fp (.app b z)) (h2 : Fp (.app z (.app b z)))
    (h3 : Fp (.app (.app b z) (.app z (.app b z)))) : ∀ r, Fp (qseq z (.app b z) (r + 1)) := by
  intro r
  obtain _ | _ | _ | r := r
  · exact h1
  · exact h2
  · exact h3
  · have e : qseq z (.app b z) (r + 4) =
        .app (qseq z (.app b z) (r + 2)) (qseq z (.app b z) (r + 3)) := rfl
    show Fp (qseq z (.app b z) (r + 4))
    rw [e]
    exact .hl (hl_of_dull (not_ready_qseq hz r) (qseq_wide hz (r + 3)))

theorem fp_towerHead {z b : STerm} (k : ℕ) (hz : ¬ IsTower z) (h1 : Fp (.app b z))
    (h2 : Fp (.app z (.app b z))) (h3 : Fp (.app (.app b z) (.app z (.app b z)))) :
    Fp (.app (.app (.app .s (tower (k + 1))) b) z) :=
  .heval (heval_tower (k + 1) b z) (.Sxy (qF hz h1 h2 h3 k) (qF hz h1 h2 h3 (k + 1)))

theorem fp_SSb {z b : STerm} (hz : Fp z) (hb : Fp (.app b z)) :
    Fp (.app (.app (.app .s .s) b) z) :=
  .heval (.jump (heval_lit _ _) (heval_lit z (.app b z))) (.Sxy hz hb)

theorem hl_wideHead {x b z : STerm} (hx : ¬ IsTower x) (hz : ¬ IsTower z) :
    HL (.app (.app (.app .s x) b) z) := by
  rintro ⟨V, hV⟩
  rw [jump_iff (heval_lit x b)] at hV
  exact hl_of_dull (dull_of_wide2 hx hz) (wide_app hz) ⟨V, hV⟩

theorem dull_closure {g : STerm} (hg : Pres g) : ∀ {z : STerm}, ¬ Ready z → Fp z → Fp (.app g z) := by
  induction hg with
  | hl h => exact fun {z} _ _ => .hl (HL.app h z)
  | s => exact fun hz hF => hF.S
  | @un x hx _ => exact fun hz hF => .Sxy (.of_pres hx) hF
  | chp hp hq => exact fun hz _ => .hl (hl_of_dull (dull_of_wide2 hp.wide hq.wide) (dull_wide hz))
  | zs m n => exact fun hz _ => .hl (hl_of_dull (notReady_Z_tower ⟨0, rfl⟩ m n) (dull_wide hz))
  | @bin x b hx hb _ ihb =>
    intro z hz hF
    have hzw := dull_wide hz
    have hq2 : HL (.app z (.app b z)) := hl_of_dull hz (wide_app hzw)
    by_cases hxt : IsTower x
    · obtain ⟨k, rfl⟩ := hxt
      cases k with
      | zero => exact fp_SSb hF (ihb hz hF)
      | succ k =>
        refine fp_towerHead k hzw (ihb hz hF) (.hl hq2) ?_
        by_cases hbt : IsTower b
        · obtain ⟨j, rfl⟩ := hbt
          cases j with
          | zero => exact .Sxy hF (.hl hq2)
          | succ j =>
            have hh := heval_tower j z (.app z (.app (tower (j + 1)) z))
            have hl := qseq_hl hq2 (hl_of_dull hz hq2.wide)
            exact .heval hh (.Sxy (.hl (hl j)) (.hl (hl (j + 1))))
        · exact .hl (hl_of_dull (dull_of_wide2 hbt hzw) hq2.wide)
    · exact .hl (hl_wideHead hxt hzw)

theorem fp_Sz {g : STerm} (hg : Pres g) : ∀ {z : STerm}, ¬ IsTower z → Fp z →
    Fp (.app g (.app .s z)) := by
  induction hg with
  | hl h => exact fun {z} _ _ => .hl (HL.app h _)
  | s => exact fun _ hF => hF.S.S
  | @un x hx _ => exact fun _ hF => .Sxy (.of_pres hx) hF.S
  | chp hp hq =>
    exact fun hz _ => Fp.hl (hl_of_dull (dull_of_wide2 hp.wide hq.wide) (wide_app hz))
  | zs m n =>
    exact fun hz _ => Fp.hl (hl_of_dull (notReady_Z_tower ⟨0, rfl⟩ m n) (wide_app hz))
  | @bin x b hx hb _ ihb =>
    intro z hz hF
    have hSz : ¬ IsTower (.app .s z) := fun h => hz (app_isTower h)
    by_cases hxt : IsTower x
    · obtain ⟨k, rfl⟩ := hxt
      cases k with
      | zero => exact fp_SSb hF.S (ihb hz hF)
      | succ k =>
        have h2 : Fp (.app (.app .s z) (.app b (.app .s z))) := .Sxy hF (ihb hz hF)
        have hd2 : ¬ Ready (.app (.app .s z) (.app b (.app .s z))) :=
          dull_of_wide_head (heval_lit _ _) hz
        obtain ⟨q1, hq1, hbq1⟩ := ihb hz hF
        refine fp_towerHead k hSz ⟨q1, hq1, hbq1⟩ h2 ?_
        exact (dull_closure hq1 hd2 h2).bt (conv_app hbq1 (Conv.refl _))
    · exact .hl (hl_wideHead hxt hSz)

theorem claimC {g : STerm} (hg : Pres g) : ∀ {z : STerm}, ¬ IsTower z → Fp z →
    Fp (.app g z) ∨ (Chain g ∧ ∃ j, ¬ Fp (.app z (.app (tower (j + 1)) z))) := by
  induction hg with
  | hl h => exact fun {z} _ _ => Or.inl (.hl (HL.app h z))
  | s => exact fun _ hF => Or.inl hF.S
  | @un x hx _ => exact fun _ hF => Or.inl (.Sxy (.of_pres hx) hF)
  | chp hp hq => exact fun hz _ => Or.inl (.hl (hl_of_dull (dull_of_wide2 hp.wide hq.wide) hz))
  | zs m n => exact fun hz _ => Or.inl (.hl (hl_of_dull (notReady_Z_tower ⟨0, rfl⟩ m n) hz))
  | @bin x b hx hb _ ihb =>
    intro z hz hF
    by_cases hxt : IsTower x
    · obtain ⟨k, rfl⟩ := hxt
      rcases ihb hz hF with h1 | ⟨hc, j, hj⟩
      swap
      · exact Or.inr ⟨.pre k hc, j, hj⟩
      cases k with
      | zero => exact Or.inl (fp_SSb hF h1)
      | succ k =>
        obtain ⟨z', hz', hzz'⟩ := hF
        by_cases h2 : Fp (.app z (.app b z))
        · obtain ⟨q1, hq1, hbq1⟩ := h1
          refine Or.inl (fp_towerHead k hz ⟨q1, hq1, hbq1⟩ h2 ?_)
          exact (dull_closure hq1 (dull_of_wide2 hz (wide_app hz)) h2).bt (conv_app hbq1 (Conv.refl _))
        · by_cases hbt : IsTower b
          · obtain ⟨j, rfl⟩ := hbt
            cases j with
            | zero => exact absurd ((fp_Sz hz' hz ⟨z', hz', hzz'⟩).bt (conv_app hzz' (Conv.refl _))) h2
            | succ j => exact Or.inr ⟨.base k j, j, h2⟩
          · exact absurd ((dull_closure hz' (dull_of_wide2 hbt hz) h1).bt (conv_app hzz' (Conv.refl _))) h2
    · exact Or.inl (.hl (hl_wideHead hxt hz))

theorem fp_wide {g z : STerm} (hg : Fp g) (hz : ¬ IsTower z) (hF : Fp z) : Fp (.app g z) := by
  obtain ⟨g', hg', hgg'⟩ := hg
  refine Fp.bt (conv_app hgg' (Conv.refl z)) ?_
  by_contra h
  rcases claimC hg' hz hF with h' | ⟨hc, j, hj⟩
  · exact h h'
  obtain ⟨z', hz', hzz'⟩ := hF
  have hcz : Fp (.app (tower (j + 1)) z) := .Sxy (.of_pres (pres_tower j)) ⟨z', hz', hzz'⟩
  rcases claimC hz' (wide_app_left (by simp [tower]) : ¬ IsTower (.app (tower (j + 1)) z)) hcz with
    h2 | ⟨hc', -⟩
  · exact hj (h2.bt (conv_app hzz' (Conv.refl _)))
  · exact h (Fp.bt (conv_app (Conv.refl _) hzz') (.of_pres (.chp hc hc')))

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def HTower : Prop := ∀ f, Pres f → ∀ k, Fp (.app f (tower k))

def HForestC : Prop := ∀ t : STerm, ∃ p, Pres p ∧ Conv t p

theorem forest_of_tower (HT : HTower) : HForestC := by
  intro t
  induction t with
  | s => exact ⟨_, .s, Conv.refl _⟩
  | app f z ihf ihz =>
    by_cases hz : IsTower z
    · obtain ⟨k, rfl⟩ := hz
      obtain ⟨f', hf', hff'⟩ := ihf
      exact (HT f' hf' k).bt (conv_app hff' (Conv.refl _))
    · exact fp_wide ihf hz ihz

theorem noUnary_of_tower (HT : HTower) : HNoUnary :=
  noUnary_of_forest fun t => (forest_of_tower HT t).imp fun _ h => ⟨h.1, conv_BT h.2⟩

theorem fp_tower_app (k : ℕ) {v : STerm} (hv : Fp v) : Fp (.app (tower k) v) := by
  cases k with
  | zero => exact hv.S
  | succ k => exact .Sxy (.of_pres (pres_tower k)) hv

theorem heval_GaU (a : ℕ) (U : STerm) :
    HEval (.app (G (a + 1)) U) (.app (.app .s U) (.app (G a) U)) :=
  .jump (heval_lit .s (G a)) (heval_lit U _)

theorem dull_G0U (U : STerm) : ¬ Ready (.app (G 0) U) := by
  have h : HEval (.app (G 0) U) (.app (.app .s (.app T2 U)) (.app U (.app T2 U))) :=
    .jump (heval_lit T2 T2) (.jump (heval_lit .s U) (heval_lit _ _))
  exact dull_of_wide_head h (wide_app_left (by simp [T2]))

theorem fp_GaUv (k : ℕ) : ∀ (a : ℕ) {v : STerm}, ¬ Ready v →
    Fp (.app (.app (G a) (tower (k + 1))) v) := by
  intro a
  induction a with
  | zero => exact fun hv => .hl (hl_of_dull (dull_G0U _) (dull_wide hv))
  | succ a ih =>
    intro v hv
    have hvw := dull_wide hv
    set Y := STerm.app (.app (G a) (tower (k + 1))) v
    have hY : Fp Y := ih hv
    have hYd : ¬ Ready Y := dull_of_wide2 (wide_app_left (G_ne_s a)) hvw
    have hh : HEval (.app (.app (G (a + 1)) (tower (k + 1))) v)
        (.app (.app .s (qseq Y (.app v Y) k)) (qseq Y (.app v Y) (k + 1))) :=
      .jump (heval_GaU a _) (heval_tower k v Y)
    refine Fp.heval hh ?_
    · have hq1 : HL (.app v Y) := hl_of_dull hv (dull_wide hYd)
      have hr : ∀ r, Fp (qseq Y (.app v Y) r) := by
        intro r
        cases r with
        | zero => exact hY
        | succ r =>
          refine .hl ?_
          have hd : ∀ j, ¬ Ready (qseq Y (.app v Y) j) := by
            intro j
            induction j using Nat.strong_induction_on with
            | _ j ihj =>
              match j with
              | 0 => exact hYd
              | 1 => exact hq1.dull
              | j + 2 =>
                show ¬ Ready (.app (qseq Y (.app v Y) j) (qseq Y (.app v Y) (j + 1)))
                exact (hl_of_dull (ihj j (by omega)) (dull_wide (ihj (j + 1) (by omega)))).dull
          cases r with
          | zero => exact hq1
          | succ r =>
            show HL (.app (qseq Y (.app v Y) r) (qseq Y (.app v Y) (r + 1)))
            exact hl_of_dull (hd r) (dull_wide (hd (r + 1)))
      exact .Sxy (hr k) (hr (k + 1))

theorem fp_ZU (m n k : ℕ) : Fp (.app (Z m n) (tower k)) := by
  cases k with
  | zero => exact .of_pres (.zs m n)
  | succ k =>
    have c1 := conv_of_reflTransGen (heval_Zs (m, n)).redStar
    have c2 := (conv_appL (b := tower (k + 1)) c1).trans (Conv.step (Red.redex _ _ _))
    exact (fp_GaUv k _ (notReady_Z_tower ⟨k + 1, rfl⟩ _ _)).bt (c2)

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def Low (x : STerm) : Prop := RSuf T2 x

inductive LM (z : STerm) : STerm → Prop
  | base : LM z z
  | mul {x t : STerm} : Low x → LM z t → LM z (.app x t)

def HLowMult : Prop := ∀ (k : ℕ) (z t : STerm), Low z → Fp (.app z (tower k)) → LM z t →
  Fp (.app t (tower k))

theorem low_tower : ∀ k, Low (tower (k + 1))
  | 0 => .refl
  | k + 1 => .app (low_tower k)

theorem low_S_tower : ∀ h, Low (.app .s (tower h))
  | 0 => .refl
  | h + 1 => .app (low_tower h)

theorem conv_bt_step {a b : STerm} (h : Red a b) : Conv a b := .step h

theorem lowArg (k : ℕ) : ∀ (n : ℕ) (x : STerm), leaves x = n → Low x → ∀ {v : STerm},
    ¬ IsTower v → Fp v → Fp (.app (.app x (tower k)) v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hn hx v hv hF
  by_cases hr : Ready (.app x (tower k))
  · rcases (ready_app_tower_iff ⟨k, rfl⟩).1 hr with ⟨j, rfl⟩ | hD | ⟨p, hp, -⟩
    · exact fp_wide (fp_tower_app j (.of_pres (pres_tower k))) hv hF
    · cases x with
      | s => obtain ⟨b, hb⟩ := hD; cases heval_s_iff.1 hb
      | app f w =>
        rcases D_app_iff.1 hD with rfl | ⟨rfl, hDf⟩
        · have hw : Low w := by
            cases hx with
            | app h => exact h
          have hlt : leaves w < n := by
            subst hn; simp [leaves]
          have h1 := ih _ hlt w rfl hw hv hF
          have h2 : Fp (.app (.app (tower k) v) (.app (.app w (tower k)) v)) :=
            fp_wide (fp_tower_app k hF) (wide_app hv) h1
          refine h2.bt ?_
          have r1 : Red (.app (.app (.app (.app .s .s) w) (tower k)) v)
              (.app (.app (.app .s (tower k)) (.app w (tower k))) v) :=
            .appL (.redex _ _ _)
          exact (conv_bt_step r1).trans (conv_bt_step (.redex _ _ _))
        · cases hx with
          | refl => exact absurd hDf (by rintro ⟨b, hb⟩; cases heval_s_iff.1 hb)
          | app h => cases h
    · rw [heval_SpS_iff.1 hp] at hx
      cases hx with
      | app h => cases h
  · exact .hl (hl_of_dull hr hv)

theorem zS_hl (m n : ℕ) (v : STerm) : HL (.app (.app (Z m n) .s) v) := by
  have h1 := fun W => jump_iff (z := .s) (V := W) (heval_Zs (m, n))
  cases hc : zlab (m, n) with
  | zero =>
    refine HL.app (fun ⟨W, hW⟩ => ?_) v
    rw [show Z m n = Zs (m, n) from rfl, h1, hc] at hW
    exact hl_G0S ⟨_, rfl⟩ ⟨W, hW⟩
  | succ c =>
    have hh : HEval (.app (Z m n) .s) (.app (.app .s (.app (Zs (zstep (m, n))) .s))
        (.app (.app (G c) .s) (.app (Zs (zstep (m, n))) .s))) := by
      rw [show Z m n = Zs (m, n) from rfl, h1, hc]
      exact heval_GsSw c _
    rintro ⟨W, hW⟩
    rw [jump_iff hh] at hW
    exact hl_of_dull (InW.dull ⟨_, rfl⟩ v) (wide_app_left (by simp)) ⟨W, hW⟩

theorem chain_LM {p : STerm} (h : Chain p) : ∃ d, LM (tower (d + 1)) p ∧ Low p := by
  induction h with
  | base h d => exact ⟨d, .mul (low_S_tower _) .base, .app (low_tower d)⟩
  | pre h _ ih =>
    obtain ⟨d, hd, hl⟩ := ih
    exact ⟨d, .mul (low_S_tower h) hd, .app hl⟩

theorem tall_wide_app (k : ℕ) (V : STerm) : ¬ IsTower (.app (tower (k + 1)) V) :=
  wide_app_left (by simp [tower])

theorem claim2 (HLM : HLowMult) {f : STerm} (hf : Pres f) : ∀ k k',
    Fp (.app f (tower (k + 1))) ∧ Fp (.app (.app f (tower (k + 1))) (tower (k' + 1))) := by
  induction hf with
  | hl h => exact fun k k' => ⟨.hl (HL.app h _), .hl (HL.app (HL.app h _) _)⟩
  | s => exact fun k k' => ⟨fp_tower_app 0 (.of_pres (pres_tower _)),
      .Sxy (.of_pres (pres_tower _)) (.of_pres (pres_tower _))⟩
  | @un x hx ih =>
    intro k k'
    refine ⟨.Sxy (.of_pres hx) (.of_pres (pres_tower _)), ?_⟩
    have h := fp_wide (ih k' 0).1 (tall_wide_app k (tower (k' + 1)))
      (.Sxy (.of_pres (pres_tower k)) (.of_pres (pres_tower (k' + 1))))
    exact h.bt (conv_bt_step (.redex _ _ _))
  | zs m n => exact fun k k' => ⟨.hl (zS_hl m n _), .hl (HL.app (zS_hl m n _) _)⟩
  | @bin x y hx hy ihx ihy =>
    intro k k'
    have hfU : Fp (.app (.app (.app .s x) y) (tower (k + 1))) := by
      refine Fp.bt (conv_bt_step (.redex _ _ _)) ?_
      by_cases hys : y = .s
      · subst hys
        exact (ihx k (k + 1)).2
      · exact fp_wide (ihx k 0).1 (wide_app_left hys) (ihy k 0).1
    refine ⟨hfU, ?_⟩
    refine Fp.bt (conv_bt_step (.appL (.redex _ _ _))) ?_
    exact HLM (k' + 1) _ _ (.app (low_tower k)) (ihy k k').2
      (.mul (.app (low_tower k)) .base)
  | @chp p q hp hq =>
    intro k k'
    obtain ⟨d, hd, -⟩ := chain_LM hq
    obtain ⟨-, -, hlp⟩ := chain_LM hp
    refine ⟨HLM (k + 1) _ _ (low_tower d) (fp_tower_app (d + 1) (.of_pres (pres_tower _)))
      (.mul hlp hd), ?_⟩
    obtain ⟨-, -, hlq⟩ := chain_LM hq
    exact HLM (k' + 1) _ _ (low_tower k) (fp_tower_app (k + 1) (.of_pres (pres_tower _)))
      (.mul (.app hlq) .base)

theorem htower_of_lowMult (HLM : HLowMult) : HTower := by
  intro f hf k
  cases k with
  | succ k => exact (claim2 HLM hf k 0).1
  | zero =>
    induction hf with
    | hl h => exact .hl (HL.app h _)
    | s => exact fp_tower_app 0 (.of_pres .s)
    | @un x hx _ => exact .Sxy (.of_pres hx) (.of_pres .s)
    | zs m n => exact .hl (zS_hl m n _)
    | @bin x y hx hy ihx ihy =>
      refine Fp.bt (conv_bt_step (.redex _ _ _)) ?_
      by_cases hys : y = .s
      · subst hys
        obtain ⟨g, hg, hxg⟩ := ihx
        exact (claim2 HLM hg 0 0).1.bt (conv_app hxg (Conv.refl _))
      · exact fp_wide ihx (wide_app_left hys) ihy
    | @chp p q hp hq =>
      obtain ⟨d, hd, -⟩ := chain_LM hq
      obtain ⟨-, -, hlp⟩ := chain_LM hp
      exact HLM 0 _ _ (low_tower d) (fp_tower_app (d + 1) (.of_pres (pres_tower _))) (.mul hlp hd)

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem Low.ne_s {x : STerm} (h : Low x) : x ≠ .s := by
  rintro rfl
  cases h

theorem lm_low {z t : STerm} (hz : Low z) (h : LM z t) : Low t := by
  induction h with
  | base => exact hz
  | mul _ _ ih => exact .app ih

theorem low_bin_ne_T2 {x c d : STerm} (h : HEval x (.app (.app .s c) d)) : x ≠ T2 := by
  rintro rfl
  exact stable_Sb .s c d h

theorem lm_head {z : STerm} (hz : Low z) {t V : STerm} (h : HEval t V) :
    ∀ x t', t = .app x t' → Low x → LM z t' → ∀ a b, V = .app (.app .s a) b →
      (a = .s ∨ Low a) ∧ LM z b := by
  induction h with
  | s => intro x t' ht; cases ht
  | nullary _ _ => intro x t' _ _ _ a b hV; cases hV
  | unary hf _ =>
    intro x t' ht hx hlm a b hV
    injection ht with h1 h2
    subst h1 h2
    injection hV with h3 h4
    injection h3 with _ h5
    subst h4 h5
    rw [heval_to_Sx hf _ rfl] at hx
    refine ⟨?_, hlm⟩
    cases hx with
    | refl => exact Or.inl rfl
    | app h => exact Or.inr h
  | @jump f c d w V' hf _ _ ihj =>
    intro x t' ht hx hlm a b hV
    injection ht with h1 h2
    subst h1 h2
    have hd : Low d := rsuf_step hx (low_bin_ne_T2 hf) ⟨c, hf⟩
    exact ihj (.app c w) (.app d w) rfl (.app (lm_low hz hlm)) (.mul hd hlm) a b hV

theorem lm_conv {t a b U : STerm} (h : HEval t (.app (.app .s a) b)) :
    Conv (.app t U) (.app (.app a U) (.app b U)) :=
  ((conv_appL (conv_of_reflTransGen h.redStar)).trans (.step (.redex _ _ _)))

theorem lm_ne_s {z t : STerm} (hz : Low z) (h : LM z t) : t ≠ .s := (lm_low hz h).ne_s

theorem lowMult : HLowMult := by
  intro k z t hz hzU hlm
  have key : ∀ n t, LM z t → (∃ u, RayN n t u ∧ ((¬ ∃ y, RayStep y u) ∨ ∃ m n', u = Z m n')) →
      Fp (.app t (tower k)) := by
    intro n
    induction n with
    | zero =>
      rintro t hlm ⟨u, hu, hend⟩
      simp only [RayN] at hu
      subst hu
      rcases hend with hst | ⟨m, n', rfl⟩
      · cases hlm with
        | base => exact hzU
        | @mul x t' hx _ =>
          refine .hl (HL.app (fun ⟨V, hV⟩ => ?_) _)
          rcases hV.isHead with rfl | ⟨b, rfl⟩ | ⟨a, b, rfl⟩
          · cases heval_to_s hV
          · injection heval_to_Sx hV b rfl with e1 _
            exact hx.ne_s e1
          · exact hst ⟨b, a, hV⟩
      · exact fp_ZU m n' k
    | succ n ih =>
      rintro t hlm ⟨u, ⟨y, ⟨a, ha⟩, hyu⟩, hend⟩
      cases hlm with
      | base => exact hzU
      | @mul x t' hx hlm' =>
        obtain ⟨ha', hly⟩ := lm_head hz ha x t' rfl hx hlm' a y rfl
        have hyU := ih y hly ⟨u, hyu, hend⟩
        have hyw : ¬ IsTower (.app y (tower k)) := wide_app_left (lm_ne_s hz hly)
        refine Fp.bt (lm_conv ha) ?_
        rcases ha' with rfl | hal
        · exact .Sxy (.of_pres (pres_tower k)) hyU
        · exact lowArg k _ a rfl hal hyw hyU
  rcases rayFin_or_rayZ t with ⟨n, u, hu, hst⟩ | ⟨n, s, hs⟩
  · exact key n t hlm ⟨u, hu, Or.inl hst⟩
  · exact key n t hlm ⟨_, hs, Or.inr ⟨s.1, s.2, rfl⟩⟩

theorem htower : HTower := htower_of_lowMult lowMult

theorem forestC : HForestC := forest_of_tower htower

theorem forest : HForest := fun t => (forestC t).imp fun _ h => ⟨h.1, conv_BT h.2⟩

theorem noUnary : HNoUnary := noUnary_of_forest forest

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem

def E (a b : STerm) : Prop := ∀ n, Lev n a b

theorem E_adm : Adm E where
  refl a n := (lev_adm n).refl a
  symm h n := (lev_adm n).symm (h n)
  trans h h' n := (lev_adm n).trans (h n) (h' n)
  app h h' n := (lev_adm n).app (h n) (h' n)
  conv h n := conv_lev n h
  bt h := h 0
  unary h n := (lev_adm n).unary (h n)
  fork hfg hzw hf hg :=
    ⟨fun h => ⟨fun n => (((lev_adm n).fork hfg (hzw n) hf hg).1 (h n)).1,
               fun n => (((lev_adm n).fork hfg (hzw n) hf hg).1 (h n)).2⟩,
     fun ⟨h1, h2⟩ n => ((lev_adm n).fork hfg (hzw n) hf hg).2 ⟨h1 n, h2 n⟩⟩

theorem lev_mono {m n : ℕ} (h : m ≤ n) {a b : STerm} (hab : Lev n a b) : Lev m a b := by
  induction h with
  | refl => exact hab
  | step _ ih => exact ih (lev_succ_le _ hab)

theorem E_fixed {a b : STerm} {res : Option (List (STerm × STerm))}
    (h : RowR (initB a) (initB b) res) : E a b ↔ F E a b := by
  constructor
  · intro hab
    have hrow : ∀ n, AllR (Lev n) res := fun n => (lev_succ_iff_row n h).1 (hab (n + 1))
    obtain ⟨ps, rfl, -⟩ := hrow 0
    have hall : AllR E (some ps) := ⟨ps, rfl, fun p hp n => by
      obtain ⟨qs, hq, hqs⟩ := hrow n
      cases hq
      exact hqs p hp⟩
    have := row_complete E_adm h (CB_initB a) (CB_initB b) (BotR_initB E_adm a b) hall
    simpa [MatchB, initB, F] using this
  · intro hab n
    exact lev_mono (Nat.le_succ n) (show Lev (n + 1) a b from by
      obtain ⟨A, B, h1, h2, h3⟩ := hab
      exact ⟨A, B, h1, h2, h3.imp fun _ _ he => ⟨he.1 n, he.2 n⟩⟩)

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem

inductive Above (X : STerm) : STerm → Prop
  | one (f : STerm) : Above X (.app f X)
  | more (f : STerm) {Y : STerm} : Above X Y → Above X (.app f Y)

theorem initB_app (f Y : STerm) : initB (.app f Y) = initB Y ++ [(f, Y)] := by
  simp [initB, init]

theorem initB_above {X t : STerm} (h : Above X t) : ∃ e M, initB t = initB X ++ e :: M := by
  induction h with
  | one f => exact ⟨(f, X), [], initB_app f X⟩
  | @more f Y _ ih =>
    obtain ⟨e, M, hM⟩ := ih
    exact ⟨e, M ++ [(f, Y)], by rw [initB_app, hM]; simp⟩

theorem row_prefix : ∀ (L : List Edge) (e : Edge) (M : List Edge), RowR L (L ++ e :: M) none
  | [], _, _ => .nilL
  | (f, z) :: L, e, M => by
    have := RowR.ok (res := none) Iff.rfl (BT.refl f) (BT.refl z) (row_prefix L e M)
    simpa using this

theorem not_conv_above {X t : STerm} (h : Above X t) : ¬ Conv X t := by
  intro hc
  obtain ⟨e, M, hM⟩ := initB_above h
  have hrow : RowR (initB X) (initB t) none := by rw [hM]; exact row_prefix _ e M
  obtain ⟨ps, hps, -⟩ := (lev_succ_iff_row 0 hrow).1 (conv_lev 1 hc)
  cases hps

theorem not_conv_app_self (f X : STerm) : ¬ Conv X (.app f X) := not_conv_above (.one f)

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem

open Classical in

noncomputable def headO (t : STerm) : Option STerm :=
  if h : HasHead t then some (Classical.choose h) else none

theorem headO_eq_some {t V : STerm} (h : HEval t V) : headO t = some V := by
  have hh : HasHead t := ⟨V, h⟩
  unfold headO
  rw [dite_eq_left_of_eq_true (eq_true hh)]
  rw [HEval.deterministic (Classical.choose_spec hh) h]

theorem headO_eq_none {t : STerm} (h : ¬ HasHead t) : headO t = none := by
  unfold headO
  rw [dite_eq_right_of_eq_false (eq_false h)]

theorem headO_some_iff {t V : STerm} : headO t = some V ↔ HEval t V := by
  constructor
  · intro h
    by_cases hh : HasHead t
    · obtain ⟨W, hW⟩ := hh
      rw [headO_eq_some hW] at h
      cases h; exact hW
    · rw [headO_eq_none hh] at h; cases h
  · exact headO_eq_some

def hsO (n : ℕ) (t : STerm) : Option (Option STerm) :=
  match headF n t with
  | some V => some (some V)
  | none => if Hf n t = some false then some none else none

theorem hsO_primrec : Primrec₂ hsO := by
  have h1 : Primrec fun p : ℕ × STerm =>
      @Option.casesOn STerm (fun _ => Option (Option STerm)) (headF p.1 p.2)
        (if Hf p.1 p.2 = some false then some none else none) (fun V => some (some V)) :=
    Primrec.option_casesOn (headF_primrec.comp Primrec.fst Primrec.snd)
      (Primrec.ite (Primrec.eq.comp (Hf_primrec.comp Primrec.fst Primrec.snd) (Primrec.const _))
        (Primrec.const _) (Primrec.const _))
      (Primrec.option_some.comp (Primrec.option_some.comp Primrec.snd)).to₂
  refine h1.of_eq fun p => ?_
  cases h : headF p.1 p.2 <;> simp [hsO, h]

theorem hsO_spec {n : ℕ} {t : STerm} {r : Option STerm} (h : hsO n t = some r) : r = headO t := by
  unfold hsO at h
  split at h
  · rename_i V hV
    cases h
    exact (headO_eq_some (headF_sound hV)).symm
  · split at h
    · rename_i hf
      cases h
      have := Hf_sound n t false hf
      exact (headO_eq_none fun hh => by simpa using this.2 hh).symm
    · cases h

theorem hsO_dom (t : STerm) : ∃ n r, hsO n t = some r := by
  by_cases hh : HasHead t
  · obtain ⟨V, hV⟩ := hh
    obtain ⟨N, hN⟩ := headF_complete hV
    exact ⟨N, some V, by simp [hsO, hN N le_rfl]⟩
  · obtain ⟨N, hN⟩ := Hf_complete t
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hN N le_rfl)
    have hv' : v = false := by
      have := Hf_sound N t v hv
      cases v
      · rfl
      · exact absurd (this.1 rfl) hh
    subst hv'
    have hF : headF N t = none := by
      cases h : headF N t with
      | none => rfl
      | some V => exact absurd ⟨V, headF_sound h⟩ hh
    exact ⟨N, none, by simp [hsO, hF, hv]⟩

theorem headO_computable : Computable headO := by
  have hf : Computable₂ fun (t : STerm) (n : ℕ) => hsO n t :=
    (hsO_primrec.comp Primrec.snd Primrec.fst).to_comp.to₂
  refine Partrec.of_eq_tot (Partrec.rfindOpt hf) fun t => ?_
  obtain ⟨n, r, hr⟩ := hsO_dom t
  obtain ⟨a, ha⟩ := Part.dom_iff_mem.1 ((Nat.rfindOpt_dom (f := fun n => hsO n t)).2 ⟨n, r, Option.mem_def.2 hr⟩)
  obtain ⟨m, hm⟩ := Nat.rfindOpt_spec ha
  rw [← hsO_spec hm]
  exact ha

def binC (V : STerm) : Option (STerm × STerm) :=
  if isSxy V then some (rgt (lft V), rgt V) else none

theorem binC_primrec : Primrec binC :=
  Primrec.ite (Primrec.eq.comp isSxy_primrec (Primrec.const true))
    (Primrec.option_some.comp ((rgt_primrec.comp lft_primrec).pair rgt_primrec)) (Primrec.const none)

theorem binC_some {V a b : STerm} : binC V = some (a, b) ↔ V = .app (.app .s a) b := by
  unfold binC
  constructor
  · intro h
    split at h
    · rename_i hs
      obtain ⟨x, y, rfl⟩ := (isSxy_iff V).1 hs
      cases h; rfl
    · cases h
  · rintro rfl
    simp [(isSxy_iff _).2 ⟨a, b, rfl⟩, lft, rgt]

noncomputable def rayStepO (t : STerm) : Option STerm :=
  (headO t).bind fun V => (binC V).map Prod.snd

theorem rayStepO_computable : Computable rayStepO :=
  Computable.option_bind headO_computable
    (Computable.option_map (binC_primrec.to_comp.comp Computable.snd)
      (Computable.snd.comp Computable.snd).to₂).to₂

theorem rayStepO_some {t y : STerm} : rayStepO t = some y ↔ RayStep y t := by
  unfold rayStepO RayStep
  constructor
  · intro h
    obtain ⟨V, hV, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Option.map_eq_some_iff.1 h2
    rw [binC_some] at hab
    subst hab
    exact ⟨a, headO_some_iff.1 hV⟩
  · rintro ⟨x, hx⟩
    rw [headO_eq_some hx]
    simp [binC_some.2 rfl]

theorem rayStepO_none {t : STerm} : rayStepO t = none ↔ ¬ ∃ y, RayStep y t := by
  constructor
  · rintro h ⟨y, hy⟩; rw [rayStepO_some.2 hy] at h; cases h
  · intro h
    cases e : rayStepO t with
    | none => rfl
    | some y => exact absurd ⟨y, rayStepO_some.1 e⟩ h

noncomputable def rayIt (f : STerm) : ℕ → Option STerm
  | 0 => some f
  | k + 1 => (rayIt f k).bind rayStepO

theorem rayIt_computable : Computable₂ rayIt := by
  have : Computable fun p : STerm × ℕ =>
      Nat.rec (motive := fun _ => Option STerm) (some p.1) (fun _ IH => IH.bind rayStepO) p.2 :=
    Computable.nat_rec Computable.snd (Computable.option_some.comp Computable.fst)
      (Computable.option_bind (Computable.snd.comp Computable.snd)
        (rayStepO_computable.comp Computable.snd).to₂).to₂
  refine this.of_eq fun p => ?_
  obtain ⟨f, k⟩ := p
  induction k with
  | zero => rfl
  | succ k ih => simp only [rayIt] at ih ⊢; rw [← ih]

theorem rayIt_some {f u : STerm} : ∀ {k : ℕ}, rayIt f k = some u ↔ RayN k f u := by
  intro k
  induction k generalizing u with
  | zero => simp only [rayIt, Option.some.injEq, RayN]
  | succ k ih =>
    simp only [rayIt]
    constructor
    · intro h
      obtain ⟨v, hv, h2⟩ := Option.bind_eq_some_iff.1 h
      exact RayN.succ' (ih.1 hv) (rayStepO_some.1 h2)
    · intro h
      obtain ⟨v, hv, h1⟩ := RayN.split (k := k) (l := 1) h
      obtain ⟨y, hy, hy'⟩ := h1
      simp only [RayN] at hy'
      subst hy'
      exact Option.bind_eq_some_iff.2 ⟨v, ih.2 hv, rayStepO_some.2 hy⟩

def gOf : STerm → Option ℕ :=
  foldT none fun a b _ rb => if STerm.app a b = G 0 then some 0 else if a = T2 then rb.map (· + 1)
    else none

theorem gOf_primrec : Primrec gOf := by
  apply foldT_primrec
  exact Primrec.ite (Primrec.eq.comp (app_primrec.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) (Primrec.const _)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const _))
      (Primrec.option_map (Primrec.snd.comp Primrec.snd) (Primrec.succ.comp Primrec.snd).to₂)
      (Primrec.const _))

theorem T2_ne_G0 : STerm.app T2 (G 0) ≠ G 0 ∧ ∀ m, STerm.app T2 (G m) ≠ G 0 := by
  refine ⟨fun h => ?_, fun m h => ?_⟩ <;> simp [G, T2] at h

theorem gOf_G : ∀ m, gOf (G m) = some m
  | 0 => by simp [gOf, foldT, G]
  | m + 1 => by
    have ih := gOf_G m
    simp only [gOf] at ih ⊢
    show (if STerm.app T2 (G m) = G 0 then _ else _) = _
    simp [T2_ne_G0.2 m, ih]

theorem gOf_some : ∀ {t : STerm} {m : ℕ}, gOf t = some m → t = G m
  | .s, m, h => by simp [gOf, foldT] at h
  | .app a b, m, h => by
    simp only [gOf, foldT] at h
    split at h
    · rename_i he; cases h; exact he
    · split at h
      · rename_i ha
        subst ha
        obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.1 h
        rw [gOf_some hm']; rfl
      · cases h

def zOf (u : STerm) : Option (ℕ × ℕ) :=
  if u = .s then none else (gOf (lft u)).bind fun m => (gOf (rgt u)).map fun n => (m, n)

theorem zOf_primrec : Primrec zOf :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const _)) (Primrec.const _)
    (Primrec.option_bind (gOf_primrec.comp lft_primrec)
      (Primrec.option_map (gOf_primrec.comp (rgt_primrec.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)

theorem zOf_Z (m n : ℕ) : zOf (Z m n) = some (m, n) := by
  simp [zOf, Z, lft, rgt, gOf_G]

theorem zOf_some {u : STerm} {s : ℕ × ℕ} (h : zOf u = some s) : u = Zs s := by
  unfold zOf at h
  split at h
  · cases h
  · obtain ⟨m, hm, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h2
    cases u with
    | s => contradiction
    | app a b =>
      simp only [lft, rgt] at hm hn
      rw [gOf_some hm, gOf_some hn]; rfl

theorem tri_primrec : Primrec tri := by
  have : Primrec (Nat.rec (motive := fun _ => ℕ) 0 fun n IH => IH + (n + 1)) :=
    Primrec.nat_rec₁ 0 (Primrec.nat_add.comp Primrec.snd (Primrec.succ.comp Primrec.fst))
  refine this.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [tri] at ih ⊢; rw [← ih]

noncomputable def rinfo (f : STerm) (k : ℕ) : Option (Bool × ℕ × ℕ) :=
  (rayIt f k).bind fun u =>
    if rayStepO u = none then some (true, k, 0) else (zOf u).map fun s => (false, k + s.1, tri s.2)

theorem rinfo_computable : Computable₂ rinfo := by
  have hin : Computable₂ fun (p : STerm × ℕ) (u : STerm) =>
      if rayStepO u = none then some (true, p.2, 0)
      else (zOf u).map fun s => (false, p.2 + s.1, tri s.2) := by
    have hc : Computable fun q : (STerm × ℕ) × STerm =>
        cond (decide (rayStepO q.2 = none)) (some (true, q.1.2, 0))
          ((zOf q.2).map fun s => (false, q.1.2 + s.1, tri s.2)) :=
      Computable.cond
        ((Primrec.eq.comp Primrec.id (Primrec.const none)).decide.to_comp.comp
          (rayStepO_computable.comp Computable.snd))
        (Computable.option_some.comp ((Computable.const true).pair
          ((Computable.snd.comp Computable.fst).pair (Computable.const 0))))
        (Computable.option_map (zOf_primrec.to_comp.comp Computable.snd)
          ((Computable.const false).pair ((Primrec.nat_add.to_comp.comp
            (Computable.snd.comp (Computable.fst.comp Computable.fst))
            (Computable.fst.comp Computable.snd)).pair
            (tri_primrec.to_comp.comp (Computable.snd.comp Computable.snd)))).to₂)
    refine hc.of_eq fun q => ?_
    by_cases h : rayStepO q.2 = none <;> simp [h]
  exact Computable.option_bind rayIt_computable hin

theorem rinfo_dom (f : STerm) : (Nat.rfindOpt (rinfo f)).Dom := by
  apply Nat.rfindOpt_dom.2
  rcases rayFin_or_rayZ f with ⟨k, u, hk, hu⟩ | ⟨k, s, hk⟩
  · refine ⟨k, (true, k, 0), ?_⟩
    simp [rinfo, rayIt_some.2 hk, rayStepO_none.2 hu]
  · refine ⟨k, (false, k + s.1, tri s.2), ?_⟩
    have hstep : rayStepO (Zs s) ≠ none := fun h => rayStepO_none.1 h ⟨_, _, heval_Zs s⟩
    have hz : zOf (Zs s) = some s := zOf_Z s.1 s.2
    simp [rinfo, rayIt_some.2 hk, hstep, hz]

noncomputable def rayD (f : STerm) : Bool × ℕ × ℕ := (Nat.rfindOpt (rinfo f)).get (rinfo_dom f)

theorem rayD_computable : Computable rayD :=
  Partrec.of_eq_tot (Partrec.rfindOpt rinfo_computable) fun _ => Part.get_mem _

theorem rayD_spec (f : STerm) :
    ((rayD f).1 = true ↔ RayFin f) ∧ clock f = ((rayD f).2.1 : ℤ) - (rayD f).2.2 := by
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec (Part.get_mem (rinfo_dom f))
  change rinfo f k = some (rayD f) at hk
  unfold rinfo at hk
  obtain ⟨u, hu, h2⟩ := Option.bind_eq_some_iff.1 hk
  have hu' := rayIt_some.1 hu
  split at h2
  · rename_i hs
    rw [← Option.some.inj h2]
    have hn := rayStepO_none.1 hs
    exact ⟨by simpa using ⟨k, u, hu', hn⟩, by rw [clock_fin hu' hn]; simp⟩
  · obtain ⟨s, hs, hd⟩ := Option.map_eq_some_iff.1 h2
    rw [← hd]
    have := zOf_some hs
    subst this
    refine ⟨by simpa using not_rayFin_of_rayZ ⟨k, s, hu'⟩, ?_⟩
    rw [clock_Z hu']
    simp [zclock]
    omega

theorem rayFin_computable : ComputablePred RayFin := by
  refine ComputablePred.computable_iff.2 ⟨fun f => (rayD f).1,
    Computable.fst.comp rayD_computable, ?_⟩
  funext f
  exact propext (rayD_spec f).1.symm

theorem clock_le_computable :
    ComputablePred fun p : STerm × STerm => clock p.1 ≤ clock p.2 := by
  refine ComputablePred.computable_iff.2 ⟨fun p => decide ((rayD p.1).2.1 + (rayD p.2).2.2 ≤
    (rayD p.2).2.1 + (rayD p.1).2.2), ?_, ?_⟩
  · exact (Primrec.nat_le.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).decide.to_comp.comp
      (((Computable.snd.comp (rayD_computable.comp Computable.fst))).pair
        (Computable.snd.comp (rayD_computable.comp Computable.snd)))
  · funext p
    rw [(rayD_spec p.1).2, (rayD_spec p.2).2]
    simp only [decide_eq_true_eq, eq_iff_iff]
    omega

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem

def UnB (V : STerm) : Prop := V ≠ .s ∧ lft V = .s

instance : DecidablePred UnB := fun V => inferInstanceAs (Decidable (V ≠ .s ∧ lft V = .s))

theorem unB_iff (V : STerm) : UnB V ↔ ∃ x, V = .app .s x := by
  constructor
  · rintro ⟨h1, h2⟩
    cases V with
    | s => exact absurd rfl h1
    | app a b => simp only [lft] at h2; subst h2; exact ⟨b, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨by simp, rfl⟩

def shapeIn (q : STerm × STerm) : Option (List (STerm × STerm)) :=
  if q.1 = .s ∧ q.2 = .s then some []
  else Option.casesOn (motive := fun _ => Option (List (STerm × STerm))) (binC q.1)
    (Option.casesOn (motive := fun _ => Option (List (STerm × STerm))) (binC q.2)
      (if UnB q.1 ∧ UnB q.2 then some [(rgt q.1, rgt q.2)] else none) fun _ => none)
    fun c => Option.casesOn (motive := fun _ => Option (List (STerm × STerm))) (binC q.2) none
      fun c' => some [(c.1, c'.1), (c.2, c'.2)]

def shapeV (o1 o2 : Option STerm) : Option (List (STerm × STerm)) :=
  Option.casesOn (motive := fun _ => Option (List (STerm × STerm))) o1
    (Option.casesOn (motive := fun _ => Option (List (STerm × STerm))) o2 (some []) fun _ => none)
    fun V => Option.casesOn (motive := fun _ => Option (List (STerm × STerm))) o2 none
      fun W => shapeIn (V, W)

noncomputable def shapeOK (p : STerm × STerm) : Option (List (STerm × STerm)) :=
  shapeV (headO p.1) (headO p.2)

theorem shapeIn_primrec : Primrec shapeIn := by
  have hU : PrimrecPred UnB :=
    PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp Primrec.id (Primrec.const _)))
      (Primrec.eq.comp lft_primrec (Primrec.const _))
  refine Primrec.ite (PrimrecPred.and (Primrec.eq.comp Primrec.fst (Primrec.const _))
    (Primrec.eq.comp Primrec.snd (Primrec.const _))) (Primrec.const (some [] : Option (List (STerm × STerm)))) ?_
  refine Primrec.option_casesOn (binC_primrec.comp Primrec.fst) ?_ ?_
  · refine Primrec.option_casesOn (binC_primrec.comp Primrec.snd) ?_
      (Primrec.const (none : Option (List (STerm × STerm)))).to₂
    exact Primrec.ite (PrimrecPred.and (hU.comp Primrec.fst) (hU.comp Primrec.snd))
      (Primrec.option_some.comp (Primrec.list_cons.comp
        ((rgt_primrec.comp Primrec.fst).pair (rgt_primrec.comp Primrec.snd)) (Primrec.const ([] : List (STerm × STerm)))))
      (Primrec.const (none : Option (List (STerm × STerm))))
  · have : Primrec fun r : (STerm × STerm) × (STerm × STerm) =>
        Option.casesOn (motive := fun _ => Option (List (STerm × STerm))) (binC r.1.2) none
          fun c' => some [(r.2.1, c'.1), (r.2.2, c'.2)] :=
      Primrec.option_casesOn (binC_primrec.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.const (none : Option (List (STerm × STerm))))
        (Primrec.option_some.comp (Primrec.list_cons.comp
          ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd))
          (Primrec.list_cons.comp
            ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.snd))
            (Primrec.const ([] : List (STerm × STerm)))))).to₂
    exact this

theorem shapeV_primrec : Primrec₂ shapeV := by
  have hin : Primrec₂ fun (p : Option STerm × Option STerm) (V : STerm) =>
      Option.casesOn (motive := fun _ => Option (List (STerm × STerm))) p.2 none fun W => shapeIn (V, W) := by
    have : Primrec fun q : (Option STerm × Option STerm) × STerm =>
        Option.casesOn (motive := fun _ => Option (List (STerm × STerm))) q.1.2 none fun W => shapeIn (q.2, W) :=
      Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (Primrec.const (none : Option (List (STerm × STerm))))
        (shapeIn_primrec.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂
    exact this
  have h : Primrec fun p : Option STerm × Option STerm =>
      Option.casesOn (motive := fun _ => Option (List (STerm × STerm))) p.1
        (Option.casesOn (motive := fun _ => Option (List (STerm × STerm))) p.2 (some []) fun _ => none)
        fun V => Option.casesOn (motive := fun _ => Option (List (STerm × STerm))) p.2 none fun W => shapeIn (V, W) :=
    Primrec.option_casesOn Primrec.fst
      (Primrec.option_casesOn Primrec.snd (Primrec.const (some [] : Option (List (STerm × STerm))))
        (Primrec.const (none : Option (List (STerm × STerm)))).to₂) hin
  exact h

theorem shapeOK_computable : Computable shapeOK :=
  shapeV_primrec.to_comp.comp (headO_computable.comp Computable.fst)
    (headO_computable.comp Computable.snd)

theorem shapeIn_s_s : shapeIn (.s, .s) = some [] := by simp [shapeIn]

theorem shapeIn_un (x x' : STerm) : shapeIn (.app .s x, .app .s x') = some [(x, x')] := by
  simp [shapeIn, binC, isSxy, lft, rgt, UnB]

theorem shapeIn_bin (x y x' y' : STerm) :
    shapeIn (.app (.app .s x) y, .app (.app .s x') y') = some [(x, x'), (y, y')] := by
  simp [shapeIn, binC, isSxy, lft, rgt]

theorem shapeIn_some {V W : STerm} {cs : List (STerm × STerm)} (hV : IsHead V) (hW : IsHead W)
    (h : shapeIn (V, W) = some cs) :
    (V = .s ∧ W = .s ∧ cs = []) ∨ (∃ x x', V = .app .s x ∧ W = .app .s x' ∧ cs = [(x, x')]) ∨
      (∃ x y x' y', V = .app (.app .s x) y ∧ W = .app (.app .s x') y' ∧ cs = [(x, x'), (y, y')]) := by
  rcases hV with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> rcases hW with rfl | ⟨x', rfl⟩ | ⟨x', y', rfl⟩ <;>
    simp [shapeIn, binC, isSxy, lft, rgt, UnB] at h ⊢ <;> subst h <;> simp

theorem BTn_succ_iff (n : ℕ) (a b : STerm) :
    BTn (n + 1) a b ↔ ∃ cs, shapeOK (a, b) = some cs ∧ ∀ c ∈ cs, BTn n c.1 c.2 := by
  unfold shapeOK
  by_cases ha : HasHead a <;> by_cases hb : HasHead b
  · obtain ⟨V, hV⟩ := ha
    obtain ⟨W, hW⟩ := hb
    rw [headO_eq_some hV, headO_eq_some hW]
    simp only [shapeV]
    constructor
    · rintro (⟨h1, -⟩ | ⟨h1, h2⟩ | ⟨x, x', h1, h2, h3⟩ | ⟨x, y, x', y', h1, h2, h3, h4⟩)
      · exact absurd ⟨_, hV⟩ h1
      · cases HEval.deterministic hV h1; cases HEval.deterministic hW h2
        exact ⟨[], shapeIn_s_s, by simp⟩
      · cases HEval.deterministic hV h1; cases HEval.deterministic hW h2
        exact ⟨_, shapeIn_un x x', by simpa using h3⟩
      · cases HEval.deterministic hV h1; cases HEval.deterministic hW h2
        exact ⟨_, shapeIn_bin x y x' y', by simp [h3, h4]⟩
    · rintro ⟨cs, hcs, hall⟩
      rcases shapeIn_some hV.isHead hW.isHead hcs with ⟨rfl, rfl, rfl⟩ | ⟨x, x', rfl, rfl, rfl⟩ |
        ⟨x, y, x', y', rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨hV, hW⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, hV, hW, hall (x, x') (by simp)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, hV, hW, hall (x, x') (by simp), hall (y, y') (by simp)⟩))
  · obtain ⟨V, hV⟩ := ha
    rw [headO_eq_some hV, headO_eq_none hb]
    simp only [shapeV]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, _, _, _, h2, _, _⟩)
      · exact (h1 ⟨V, hV⟩).elim
      all_goals exact (hb ⟨_, h2⟩).elim
    · rintro ⟨cs, h, -⟩; cases h
  · obtain ⟨W, hW⟩ := hb
    rw [headO_eq_none ha, headO_eq_some hW]
    simp only [shapeV]
    constructor
    · rintro (⟨_, h1⟩ | ⟨h2, _⟩ | ⟨_, _, h2, _, _⟩ | ⟨_, _, _, _, h2, _, _, _⟩)
      · exact (h1 ⟨W, hW⟩).elim
      all_goals exact (ha ⟨_, h2⟩).elim
    · rintro ⟨cs, h, -⟩; cases h
  · rw [headO_eq_none ha, headO_eq_none hb]
    simp only [shapeV]
    exact ⟨fun _ => ⟨[], rfl, by simp⟩, fun _ => Or.inl ⟨ha, hb⟩⟩

noncomputable def stepL' (L : List (STerm × STerm)) : Option (List (STerm × STerm)) :=
  L.foldr (fun p acc => acc.bind fun A => (shapeOK p).map (· ++ A)) (some [])

noncomputable def mapS (L : List (STerm × STerm)) (k : ℕ) : List (Option (List (STerm × STerm))) :=
  Nat.rec (motive := fun _ => List (Option (List (STerm × STerm)))) [] (fun i acc => acc ++ [shapeOK (L[i]?.getD (.s, .s))]) k

theorem mapS_computable : Computable₂ mapS :=
  (Computable.nat_rec Computable.snd (Computable.const _)
    ((Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.list_cons.comp (shapeOK_computable.comp (Computable.option_getD
        (Computable.list_getElem?.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp Computable.snd)) (Computable.const _)))
        (Computable.const []))).to₂)).to₂

theorem mapS_eq (L : List (STerm × STerm)) : ∀ k, k ≤ L.length → mapS L k = (L.take k).map shapeOK
  | 0, _ => by simp; rfl
  | k + 1, h => by
    have ih := mapS_eq L k (by omega)
    show mapS L k ++ [shapeOK (L[k]?.getD (.s, .s))] = _
    have hk : k < L.length := by omega
    rw [ih, List.getElem?_eq_getElem hk, Option.getD_some]
    simp only [List.map_take]
    rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem hk]
    rfl

def foldS (M : List (Option (List (STerm × STerm)))) : Option (List (STerm × STerm)) :=
  M.foldr (fun o acc => acc.bind fun A => o.map (· ++ A)) (some [])

theorem foldS_primrec : Primrec foldS :=
  Primrec.list_foldr Primrec.id (Primrec.const _)
    (Primrec.option_bind (Primrec.snd.comp Primrec.snd)
      (Primrec.option_map (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_append.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂).to₂

theorem stepL'_eq (L : List (STerm × STerm)) : stepL' L = foldS (mapS L L.length) := by
  rw [mapS_eq L L.length le_rfl, List.take_length, foldS, List.foldr_map]
  rfl

theorem stepL'_computable : Computable stepL' :=
  (foldS_primrec.to_comp.comp (mapS_computable.comp Computable.id
    (Primrec.list_length.to_comp))).of_eq fun L => (stepL'_eq L).symm

theorem stepL'_iff (n : ℕ) : ∀ L : List (STerm × STerm),
    (∀ p ∈ L, BTn (n + 1) p.1 p.2) ↔ ∃ L', stepL' L = some L' ∧ ∀ c ∈ L', BTn n c.1 c.2
  | [] => by simp [stepL']
  | p :: L => by
    have ih := stepL'_iff n L
    simp only [stepL', List.foldr_cons] at ih ⊢
    rw [List.forall_mem_cons, BTn_succ_iff, ih]
    constructor
    · rintro ⟨⟨cs, hcs, hc⟩, ⟨L', hL', hL⟩⟩
      refine ⟨cs ++ L', by rw [hL']; simp [hcs], fun c hc' => ?_⟩
      rcases List.mem_append.1 hc' with h | h
      · exact hc c h
      · exact hL c h
    · rintro ⟨L', hL', hall⟩
      obtain ⟨A, hA, h2⟩ := Option.bind_eq_some_iff.1 hL'
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 h2
      exact ⟨⟨cs, hcs, fun c h => hall c (List.mem_append.2 (Or.inl h))⟩,
        ⟨A, hA, fun c h => hall c (List.mem_append.2 (Or.inr h))⟩⟩

noncomputable def lvl (L : List (STerm × STerm)) : ℕ → Option (List (STerm × STerm))
  | 0 => some L
  | n + 1 => (lvl L n).bind stepL'

theorem lvl_iff : ∀ (n : ℕ) (L : List (STerm × STerm)),
    (∀ p ∈ L, BTn n p.1 p.2) ↔ ∃ L', lvl L n = some L'
  | 0, L => by simp [lvl, BTn]
  | n + 1, L => by

    have shift : ∀ m (L : List (STerm × STerm)), lvl L (m + 1) = (stepL' L).bind fun L' => lvl L' m := by
      intro m
      induction m with
      | zero => intro L; simp [lvl]
      | succ m ih =>
        intro L
        show (lvl L (m + 1)).bind stepL' = _
        rw [ih]
        cases stepL' L <;> rfl
    rw [stepL'_iff, shift]
    constructor
    · rintro ⟨L', hL', hall⟩
      obtain ⟨L'', hL''⟩ := (lvl_iff n L').1 hall
      exact ⟨L'', by rw [hL']; exact hL''⟩
    · rintro ⟨L'', h⟩
      obtain ⟨L', hL', h2⟩ := Option.bind_eq_some_iff.1 h
      exact ⟨L', hL', (lvl_iff n L').2 ⟨L'', h2⟩⟩

theorem lvl_computable : Computable₂ lvl := by
  have : Computable fun p : List (STerm × STerm) × ℕ =>
      Nat.rec (motive := fun _ => Option (List (STerm × STerm))) (some p.1)
        (fun _ IH => IH.bind stepL') p.2 :=
    Computable.nat_rec Computable.snd (Computable.option_some.comp Computable.fst)
      (Computable.option_bind (Computable.snd.comp Computable.snd)
        (stepL'_computable.comp Computable.snd).to₂).to₂
  refine this.of_eq fun p => ?_
  obtain ⟨L, k⟩ := p
  induction k with
  | zero => rfl
  | succ k ih => simp only [lvl] at ih ⊢; rw [← ih]

theorem btn_computable : ComputablePred fun p : ℕ × (STerm × STerm) => BTn p.1 p.2.1 p.2.2 := by
  refine ComputablePred.computable_iff.2 ⟨fun p => (lvl [p.2] p.1).isSome, ?_, ?_⟩
  · exact (Primrec.option_isSome.to_comp.comp (lvl_computable.comp
      (Computable.list_cons.comp Computable.snd (Computable.const [])) Computable.fst))
  · funext p
    have := lvl_iff p.1 [p.2]
    simp only [List.mem_singleton, forall_eq] at this
    rw [this, Option.isSome_iff_exists]

theorem not_BT_re : REPred fun p : STerm × STerm => ¬ BT p.1 p.2 := by
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.1 btn_computable
  have hc : Computable₂ fun (p : STerm × STerm) (n : ℕ) => !f (n, p) :=
    (Primrec.not.to_comp.comp (hf.comp (Computable.snd.pair Computable.fst))).to₂
  have hr : Partrec fun p => (Nat.rfind fun n => (Part.some (!f (n, p)))).map (fun _ => ()) :=
    (Partrec.rfind hc.partrec₂).map (Computable.const ()).to₂
  refine hr.of_eq fun p => Part.ext' ?_ (fun _ _ => rfl)
  have key : ∀ n, (!f (n, p)) = true ↔ ¬ BTn n p.1 p.2 := by
    intro n
    have := congrFun hfe (n, p)
    simp only [Bool.not_eq_true'] at this ⊢
    rw [this]
    simp
  simp only [Part.map_Dom, Part.assert, Part.some_dom, exists_prop, and_true, BT, not_forall]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 h
    exact ⟨k, (key k).1 (by simpa using Nat.rfind_spec hk)⟩
  · rintro ⟨k, hk⟩
    obtain ⟨j, hj, _⟩ := Nat.rfind_min' (p := fun n => !f (n, p)) ((key k).2 hk)
    exact Part.dom_iff_mem.2 ⟨j, hj⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem

theorem goal_of_levels
    (hdec : ComputablePred fun p : ℕ × (STerm × STerm) => Lev p.1 p.2.1 p.2.2)
    (hcore : ∀ a b, (∀ n, Lev n a b) → Conv a b) : Goal := by
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.1 hdec
  let sep : ℕ → ℕ → Bool := fun n d => !f (d, (dec n.unpair.1, dec n.unpair.2))
  have hsep : Computable₂ sep := by
    have h1 : Computable fun n : ℕ => (dec n.unpair.1, dec n.unpair.2) :=
      (dec_primrec.comp (Primrec.fst.comp Primrec.unpair)).to_comp.pair
        (dec_primrec.comp (Primrec.snd.comp Primrec.unpair)).to_comp
    exact (Primrec.not.to_comp.comp (hf.comp (Computable.snd.pair (h1.comp Computable.fst)))).to₂
  have key : ∀ n d, sep n d = true ↔ ¬ Lev d (dec n.unpair.1) (dec n.unpair.2) := by
    intro n d
    have := congrFun hfe (d, (dec n.unpair.1, dec n.unpair.2))
    simp only [sep, Bool.not_eq_true'] at this ⊢
    rw [this]; simp
  refine goal_of_separator sep hsep (fun n d h hc => (key n d).1 h (conv_lev d hc)) ?_
  intro n hn
  by_contra hc
  exact hn (hcore _ _ fun d => Classical.byContradiction fun h' => hc ⟨d, (key n d).2 h'⟩)

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem

abbrev PP := STerm × STerm
abbrev Data := List Edge × List Edge × List PP
abbrev St := Option (Option (List PP)) × Data

def mapG {α β : Type} (f : α → β) (d : α) (L : List α) (k : ℕ) : List β :=
  Nat.rec (motive := fun _ => List β) [] (fun i acc => acc ++ [f (L.getD i d)]) k

theorem mapG_eq {α β : Type} (f : α → β) (d : α) (L : List α) :
    ∀ k, k ≤ L.length → mapG f d L k = (L.take k).map f
  | 0, _ => by simp; rfl
  | k + 1, h => by
    have ih := mapG_eq f d L k (by omega)
    show mapG f d L k ++ [f (L.getD k d)] = _
    have hk : k < L.length := by omega
    rw [ih, List.getD_eq_getElem _ _ hk]
    simp only [List.map_take]
    rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem hk]
    rfl

theorem comp_list_map {α β : Type} [Primcodable α] [Primcodable β] (d : α) {f : α → β}
    (hf : Computable f) : Computable (List.map f) := by
  have h1 : Computable fun q : List α × ℕ =>
      Nat.rec (motive := fun _ => List β) [] (fun i acc => acc ++ [f (q.1.getD i d)]) q.2 :=
    Computable.nat_rec Computable.snd (Computable.const [])
      ((Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.snd)
        (Computable.list_cons.comp (hf.comp ((Primrec.list_getD d).to_comp.comp
          (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
          (Computable.const []))).to₂)
  refine (h1.comp (Computable.id.pair Primrec.list_length.to_comp)).of_eq fun L => ?_
  show mapG f d L L.length = _
  rw [mapG_eq f d L L.length le_rfl, List.take_length]

open Classical in
noncomputable def btD (p : PP) : Bool := decide (BT p.1 p.2)

open Classical in
noncomputable def clkD (p : PP) : Bool := decide (clock p.1 ≤ clock p.2)

noncomputable def rfD (f : STerm) : Bool := (rayD f).1

noncomputable def binO (f : STerm) : Option PP := (headO f).bind binC

def dummy : Data := ([], [], [])

noncomputable def core (t : (Edge × Edge) × Data) : St :=
  cond (rfD t.1.1.1 == rfD t.1.2.1)
    (cond (btD (t.1.1.1, t.1.2.1))
      (cond (btD (t.1.1.2, t.1.2.2)) (none, (t.2.1, t.2.2.1, (t.1.1.1, t.1.2.1) :: t.2.2.2))
        (some none, dummy))
      (cond (clkD (t.1.2.1, t.1.1.1))
        (Option.casesOn (motive := fun _ => St) (binO t.1.1.1) (some none, dummy) fun c =>
          (none, ((c.2, t.1.1.2) :: (.app c.1 t.1.1.2, .app c.2 t.1.1.2) :: t.2.1,
            t.1.2 :: t.2.2.1, t.2.2.2)))
        (Option.casesOn (motive := fun _ => St) (binO t.1.2.1) (some none, dummy) fun c =>
          (none, (t.1.1 :: t.2.1,
            (c.2, t.1.2.2) :: (.app c.1 t.1.2.2, .app c.2 t.1.2.2) :: t.2.2.1, t.2.2.2)))))
    (some none, dummy)

noncomputable def running (D : Data) : St :=
  Option.casesOn (motive := fun _ => St) D.1.head?
    (Option.casesOn (motive := fun _ => St) D.2.1.head? (some (some D.2.2.reverse), dummy)
      fun _ => (some none, dummy))
    fun e1 => Option.casesOn (motive := fun _ => St) D.2.1.head? (some none, dummy)
      fun e2 => core ((e1, e2), (D.1.tail, D.2.1.tail, D.2.2))

noncomputable def rstep (s : St) : St :=
  Option.casesOn (motive := fun _ => St) s.1 (running s.2) fun _ => s

noncomputable def run (s : St) (k : ℕ) : St := rstep^[k] s

open Classical in
theorem rfD_beq (f g : STerm) : (rfD f == rfD g) = decide (RayFin f ↔ RayFin g) := by
  have h1 := (rayD_spec f).1
  have h2 := (rayD_spec g).1
  unfold rfD
  cases hf : (rayD f).1 <;> cases hg : (rayD g).1 <;> simp_all

theorem run_absorb (r : Option (List PP)) (x : Data) : ∀ k, run (some r, x) k = (some r, x)
  | 0 => rfl
  | k + 1 => by
    unfold run
    rw [Function.iterate_succ_apply]
    exact run_absorb r x k

theorem run_succ (s : St) (k : ℕ) : run s (k + 1) = run (rstep s) k := by
  unfold run; rw [Function.iterate_succ_apply]

theorem binO_eq {f x y : STerm} (h : HEval f (.app (.app .s x) y)) : binO f = some (x, y) := by
  simp [binO, headO_eq_some h, binC_some.2 rfl]

theorem binO_none {f : STerm} (h : ∀ x y, ¬ HEval f (.app (.app .s x) y)) : binO f = none := by
  unfold binO
  cases e : headO f with
  | none => rfl
  | some V =>
    simp only [Option.bind_some]
    cases e2 : binC V with
    | none => rfl
    | some c =>
      obtain ⟨x, y⟩ := c
      rw [binC_some] at e2
      subst e2
      exact absurd (headO_some_iff.1 e) (h x y)

theorem run_of_rowR {B1 B2 : List Edge} {res : Option (List PP)} (h : RowR B1 B2 res) :
    ∃ k, ∀ acc, run (none, (B1, B2, acc)) k = (some (res.map (acc.reverse ++ ·)), dummy) := by
  induction h with
  | nil => exact ⟨1, fun acc => by simp [run, rstep, running]⟩
  | nilL => exact ⟨1, fun acc => by simp [run, rstep, running]⟩
  | nilR => exact ⟨1, fun acc => by simp [run, rstep, running]⟩
  | type hty =>
    exact ⟨1, fun acc => by simp [run, rstep, running, core, rfD_beq, hty]⟩
  | bad hty hfg hzw =>
    exact ⟨1, fun acc => by simp [run, rstep, running, core, rfD_beq, hty, btD, hfg, hzw]⟩
  | @ok f z g w L1 L2 res hty hfg hzw _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, fun acc => ?_⟩
    rw [run_succ]
    have : rstep (none, ((f, z) :: L1, (g, w) :: L2, acc)) = (none, (L1, L2, (f, g) :: acc)) := by
      simp [rstep, running, core, rfD_beq, hty, btD, hfg, hzw]
    rw [this, hk]
    cases res <;> simp
  | @splitL f z g w x y L1 L2 res hty hfg hc hf _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, fun acc => ?_⟩
    rw [run_succ]
    have : rstep (none, ((f, z) :: L1, (g, w) :: L2, acc)) =
        (none, ((y, z) :: (.app x z, .app y z) :: L1, (g, w) :: L2, acc)) := by
      simp [rstep, running, core, rfD_beq, hty, btD, hfg, clkD, hc, binO_eq hf]
    rw [this, hk]
  | stuckL hty hfg hc hf =>
    exact ⟨1, fun acc => by simp [run, rstep, running, core, rfD_beq, hty, btD, hfg, clkD, hc, binO_none hf]⟩
  | @splitR f z g w a b L1 L2 res hty hfg hc hg _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, fun acc => ?_⟩
    rw [run_succ]
    have hc' : ¬ clock g ≤ clock f := not_le.2 hc
    have : rstep (none, ((f, z) :: L1, (g, w) :: L2, acc)) =
        (none, ((f, z) :: L1, (b, w) :: (.app a w, .app b w) :: L2, acc)) := by
      simp [rstep, running, core, rfD_beq, hty, btD, hfg, clkD, hc', binO_eq hg]
    rw [this, hk]
  | @stuckR f z g w L1 L2 hty hfg hc hg =>
    have hc' : ¬ clock g ≤ clock f := not_le.2 hc
    exact ⟨1, fun acc => by simp [run, rstep, running, core, rfD_beq, hty, btD, hfg, clkD, hc', binO_none hg]⟩

noncomputable def rowP (p : PP) : Part (Option (List PP)) :=
  Nat.rfindOpt fun k => (run (none, (initB p.1, initB p.2, [])) k).1

theorem rowP_mem {p : PP} {res : Option (List PP)} (h : RowR (initB p.1) (initB p.2) res) :
    res ∈ rowP p := by
  obtain ⟨K, hK⟩ := run_of_rowR h
  have hK' := hK []
  simp only [List.reverse_nil, List.nil_append, Option.map_id'] at hK'
  have hdom : (rowP p).Dom := Nat.rfindOpt_dom.2 ⟨K, res, by rw [hK']; rfl⟩
  obtain ⟨r, hr⟩ := Part.dom_iff_mem.1 hdom
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hr
  have e1 : (run (none, (initB p.1, initB p.2, [])) k) = (some r, (run (none, (initB p.1, initB p.2, [])) k).2) := by
    ext1
    · exact Option.mem_def.1 hk
    · rfl
  have a1 : run (none, (initB p.1, initB p.2, [])) (k + K) =
      (some r, (run (none, (initB p.1, initB p.2, [])) k).2) := by
    unfold run at e1 ⊢
    rw [Nat.add_comm, Function.iterate_add_apply, e1]
    exact run_absorb r _ K
  have a2 : run (none, (initB p.1, initB p.2, [])) (k + K) = (some res, dummy) := by
    unfold run at hK' ⊢
    rw [Function.iterate_add_apply, hK']
    exact run_absorb res dummy k
  rw [a1] at a2
  injection a2 with e
  injection e with e
  rw [← e]; exact hr

theorem foldS_iff (R : PP → Prop) (h : PP → Option (List PP)) (Q : PP → Prop) :
    ∀ P : List PP, (∀ p ∈ P, ∃ cs, h p = some cs ∧ ∀ c ∈ cs, R c) ↔
      ∃ P', foldS (P.map h) = some P' ∧ ∀ c ∈ P', R c
  | [] => by simp [foldS]
  | p :: P => by
    have ih := foldS_iff R h Q P
    simp only [foldS, List.map_cons, List.foldr_cons] at ih ⊢
    rw [List.forall_mem_cons, ih]
    constructor
    · rintro ⟨⟨cs, hcs, hc⟩, ⟨L', hL', hL⟩⟩
      refine ⟨cs ++ L', by rw [hL']; simp [hcs], fun c hc' => ?_⟩
      rcases List.mem_append.1 hc' with h | h
      · exact hc c h
      · exact hL c h
    · rintro ⟨L', hL', hall⟩
      obtain ⟨A, hA, h2⟩ := Option.bind_eq_some_iff.1 hL'
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 h2
      exact ⟨⟨cs, hcs, fun c h => hall c (List.mem_append.2 (Or.inl h))⟩,
        ⟨A, hA, fun c h => hall c (List.mem_append.2 (Or.inr h))⟩⟩

theorem foldS_primrec' : Primrec foldS := foldS_primrec

section Levels

variable (hhalt : ∀ a b, Halts (initB a) (initB b))
include hhalt

theorem rowP_dom (p : PP) : (rowP p).Dom := by
  obtain ⟨res, h⟩ := hhalt p.1 p.2
  exact Part.dom_iff_mem.2 ⟨res, rowP_mem h⟩

end Levels

noncomputable def rowT (p : PP) : Option (List PP) := by
  classical
  exact if h : (rowP p).Dom then (rowP p).get h else none

theorem rowT_spec {p : PP} {res : Option (List PP)} (h : RowR (initB p.1) (initB p.2) res) :
    rowT p = res := by
  have hm := rowP_mem h
  unfold rowT
  rw [dite_eq_left_of_eq_true (eq_true (Part.dom_iff_mem.2 ⟨_, hm⟩))]
  exact Part.mem_unique (Part.get_mem _) hm

noncomputable def stepR (P : List PP) : Option (List PP) := foldS (P.map rowT)

noncomputable def fin0 (P : List PP) : Option (List PP) :=
  foldS (P.map fun p => cond (btD p) (some []) none)

noncomputable def lvR (P : List PP) (n : ℕ) : Option (List PP) :=
  Nat.rec (motive := fun _ => Option (List PP)) (some P) (fun _ IH => IH.bind stepR) n

theorem lvR_shift : ∀ (m : ℕ) (P : List PP), lvR P (m + 1) = (stepR P).bind fun Q => lvR Q m := by
  intro m
  induction m with
  | zero => intro P; simp [lvR]
  | succ m ih =>
    intro P
    show (lvR P (m + 1)).bind stepR = _
    rw [ih]
    cases stepR P <;> rfl

theorem all_lev_iff (hhalt : ∀ a b, Halts (initB a) (initB b)) :
    ∀ (n : ℕ) (P : List PP), (∀ p ∈ P, Lev n p.1 p.2) ↔ ∃ Q, (lvR P n).bind fin0 = some Q
  | 0, P => by
    have h0 := foldS_iff (fun _ => True) (fun p => cond (btD p) (some []) none) (fun _ => True) P
    have e : (lvR P 0).bind fin0 = foldS (P.map fun p => cond (btD p) (some []) none) := rfl
    rw [e]
    constructor
    · intro hall
      obtain ⟨Q, hQ, -⟩ := h0.1 fun p hp =>
        ⟨[], by simp [btD, show BT p.1 p.2 from hall p hp], fun _ _ => trivial⟩
      exact ⟨Q, hQ⟩
    · rintro ⟨Q, hQ⟩ p hp
      obtain ⟨cs, hcs, -⟩ := h0.2 ⟨Q, hQ, fun _ _ => trivial⟩ p hp
      by_contra hb
      simp [btD, show ¬ BT p.1 p.2 from hb] at hcs
  | n + 1, P => by
    rw [lvR_shift]
    have key : (∀ p ∈ P, Lev (n + 1) p.1 p.2) ↔ ∀ p ∈ P, ∃ cs, rowT p = some cs ∧ ∀ c ∈ cs, Lev n c.1 c.2 := by
      refine forall₂_congr fun p _ => ?_
      obtain ⟨res, hres⟩ := hhalt p.1 p.2
      rw [lev_succ_iff_row n hres, rowT_spec hres, AllR]
    rw [key, foldS_iff (fun c => Lev n c.1 c.2) rowT (fun _ => True) P, Option.bind_assoc]
    constructor
    · rintro ⟨Q, hQ, hall⟩
      obtain ⟨Q', hQ'⟩ := (all_lev_iff hhalt n Q).1 hall
      exact ⟨Q', by rw [stepR, hQ]; exact hQ'⟩
    · rintro ⟨Q', h⟩
      obtain ⟨Q, hQ, h2⟩ := Option.bind_eq_some_iff.1 h
      exact ⟨Q, hQ, (all_lev_iff hhalt n Q).2 ⟨Q', h2⟩⟩

theorem rfD_computable : Computable rfD := Computable.fst.comp rayD_computable

theorem binO_computable : Computable binO :=
  Computable.option_bind headO_computable (binC_primrec.to_comp.comp Computable.snd).to₂

theorem clkD_computable : Computable clkD := by
  obtain ⟨c, hc, hce⟩ := ComputablePred.computable_iff.1 clock_le_computable
  refine hc.of_eq fun p => ?_
  have := congrFun hce p
  unfold clkD
  by_cases h : clock p.1 ≤ clock p.2
  · simp only [h, decide_true]; simpa [h] using this.symm
  · simp only [h, decide_false]
    cases e : c p
    · rfl
    · exact absurd (by rw [this]; simpa using e) h

section Comp

variable (hBT : ComputablePred fun p : STerm × STerm => BT p.1 p.2)
include hBT

theorem btD_computable : Computable btD := by
  obtain ⟨c, hc, hce⟩ := ComputablePred.computable_iff.1 hBT
  refine hc.of_eq fun p => ?_
  have := congrFun hce p
  unfold btD
  by_cases h : BT p.1 p.2
  · simp only [h, decide_true]; simpa [h] using this.symm
  · simp only [h, decide_false]
    cases e : c p
    · rfl
    · exact absurd (by rw [this]; simpa using e) h

theorem core_computable : Computable core := by
  have hbt := btD_computable hBT
  have pf : Computable fun t : (Edge × Edge) × Data => t.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have pz : Computable fun t : (Edge × Edge) × Data => t.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have pg : Computable fun t : (Edge × Edge) × Data => t.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have pw : Computable fun t : (Edge × Edge) × Data => t.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have pL1 : Computable fun t : (Edge × Edge) × Data => t.2.1 := Computable.fst.comp Computable.snd
  have pL2 : Computable fun t : (Edge × Edge) × Data => t.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have pacc : Computable fun t : (Edge × Edge) × Data => t.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have cdone : Computable fun _ : (Edge × Edge) × Data => ((some none, dummy) : St) := Computable.const _
  have app2 : Computable₂ STerm.app := app_primrec.to_comp
  unfold core
  refine Computable.cond (Primrec.beq.to_comp.comp (rfD_computable.comp pf) (rfD_computable.comp pg))
    (Computable.cond (hbt.comp (pf.pair pg))
      (Computable.cond (hbt.comp (pz.pair pw))
        ((Computable.const none).pair (pL1.pair (pL2.pair (Computable.list_cons.comp (pf.pair pg) pacc))))
        cdone)
      (Computable.cond (clkD_computable.comp (pg.pair pf))
        (Computable.option_casesOn (binO_computable.comp pf) cdone ?_)
        (Computable.option_casesOn (binO_computable.comp pg) cdone ?_)))
    cdone
  · have z' := pz.comp (Computable.fst (β := PP))
    have L1' := pL1.comp (Computable.fst (β := PP))
    have e2 := (Computable.snd.comp Computable.fst).comp (Computable.fst (α := (Edge × Edge) × Data) (β := PP))
    have L2' := pL2.comp (Computable.fst (β := PP))
    have acc' := pacc.comp (Computable.fst (β := PP))
    have c1 : Computable fun q : ((Edge × Edge) × Data) × PP => q.2.1 := Computable.fst.comp Computable.snd
    have c2 : Computable fun q : ((Edge × Edge) × Data) × PP => q.2.2 := Computable.snd.comp Computable.snd
    exact ((Computable.const none).pair
      ((Computable.list_cons.comp (c2.pair z') (Computable.list_cons.comp
        ((app2.comp c1 z').pair (app2.comp c2 z')) L1')).pair
        ((Computable.list_cons.comp e2 L2').pair acc'))).to₂
  · have w' := pw.comp (Computable.fst (β := PP))
    have L2' := pL2.comp (Computable.fst (β := PP))
    have e1 := (Computable.fst.comp Computable.fst).comp (Computable.fst (α := (Edge × Edge) × Data) (β := PP))
    have L1' := pL1.comp (Computable.fst (β := PP))
    have acc' := pacc.comp (Computable.fst (β := PP))
    have c1 : Computable fun q : ((Edge × Edge) × Data) × PP => q.2.1 := Computable.fst.comp Computable.snd
    have c2 : Computable fun q : ((Edge × Edge) × Data) × PP => q.2.2 := Computable.snd.comp Computable.snd
    exact ((Computable.const none).pair
      ((Computable.list_cons.comp e1 L1').pair
        ((Computable.list_cons.comp (c2.pair w') (Computable.list_cons.comp
          ((app2.comp c1 w').pair (app2.comp c2 w')) L2')).pair acc'))).to₂

theorem running_computable : Computable running := by
  have hc := core_computable hBT
  have inner : Computable fun q : Data × Edge =>
      Option.casesOn (motive := fun _ => St) q.1.2.1.head? (some none, dummy)
        fun e2 => core ((q.2, e2), (q.1.1.tail, q.1.2.1.tail, q.1.2.2)) := by
    have q1 : Computable fun r : (Data × Edge) × Edge => r.1.1 := Computable.fst.comp Computable.fst
    exact Computable.option_casesOn
      (Primrec.list_head?.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)))
      (Computable.const _)
      (hc.comp (((Computable.snd.comp Computable.fst).pair Computable.snd).pair
        ((Primrec.list_tail.to_comp.comp (Computable.fst.comp q1)).pair
          ((Primrec.list_tail.to_comp.comp (Computable.fst.comp (Computable.snd.comp q1))).pair
            (Computable.snd.comp (Computable.snd.comp q1)))))).to₂
  have outer : Computable fun D : Data =>
      Option.casesOn (motive := fun _ => St) D.1.head?
        (Option.casesOn (motive := fun _ => St) D.2.1.head? (some (some D.2.2.reverse), dummy)
          fun _ => (some none, dummy))
        fun e1 => Option.casesOn (motive := fun _ => St) D.2.1.head? (some none, dummy)
          fun e2 => core ((e1, e2), (D.1.tail, D.2.1.tail, D.2.2)) :=
    Computable.option_casesOn (Primrec.list_head?.to_comp.comp Computable.fst)
      (Computable.option_casesOn (Primrec.list_head?.to_comp.comp (Computable.fst.comp Computable.snd))
        ((Computable.option_some.comp (Computable.option_some.comp (Computable.list_reverse.comp
          (Computable.snd.comp Computable.snd)))).pair (Computable.const dummy))
        (Computable.const _).to₂)
      inner.to₂
  exact outer

theorem rstep_computable : Computable rstep := by
  have h : Computable fun s : St =>
      Option.casesOn (motive := fun _ => St) s.1 (running s.2) fun _ => s :=
    Computable.option_casesOn Computable.fst ((running_computable hBT).comp Computable.snd)
      Computable.fst.to₂
  exact h

theorem run_computable : Computable₂ run := by
  have h : Computable fun q : St × ℕ => Nat.rec (motive := fun _ => St) q.1 (fun _ IH => rstep IH) q.2 :=
    Computable.nat_rec (f := fun q : St × ℕ => q.2) (g := fun q : St × ℕ => q.1)
      (h := fun (_ : St × ℕ) (p : ℕ × St) => rstep p.2) Computable.snd Computable.fst
      ((rstep_computable hBT).comp (Computable.snd.comp Computable.snd)).to₂
  refine h.of_eq fun q => ?_
  obtain ⟨s, k⟩ := q
  induction k with
  | zero => rfl
  | succ k ih =>
    show rstep (Nat.rec (motive := fun _ => St) s (fun _ IH => rstep IH) k) = run s (k + 1)
    rw [ih]; unfold run; rw [Function.iterate_succ_apply']

end Comp

def initF : STerm → List Edge := foldT [] fun a b _ rb => (a, b) :: rb

theorem initF_eq : ∀ t, initF t = init t
  | .s => rfl
  | .app f z => by
    show (f, z) :: initF z = _
    rw [initF_eq z]; rfl

theorem initB_primrec : Primrec initB := by
  have : Primrec initF := foldT_primrec [] (Primrec.list_cons.comp
    ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_reverse.comp this).of_eq fun t => by simp [initB, initF_eq]

theorem lev_computable (hBT : ComputablePred fun p : STerm × STerm => BT p.1 p.2)
    (hhalt : ∀ a b, Halts (initB a) (initB b)) :
    ComputablePred fun p : ℕ × (STerm × STerm) => Lev p.1 p.2.1 p.2.2 := by
  have hrun := run_computable hBT
  have hrow : Computable rowT := by
    have hf : Computable₂ fun (p : PP) (k : ℕ) => (run (none, (initB p.1, initB p.2, [])) k).1 :=
      (Computable.fst.comp (hrun.comp ((Computable.const none).pair
        ((initB_primrec.to_comp.comp (Computable.fst.comp Computable.fst)).pair
          ((initB_primrec.to_comp.comp (Computable.snd.comp Computable.fst)).pair
            (Computable.const [])))) Computable.snd)).to₂
    refine Partrec.of_eq_tot (Partrec.rfindOpt hf) fun p => ?_
    have hd := rowP_dom hhalt p
    show rowT p ∈ rowP p
    unfold rowT
    rw [dite_eq_left_of_eq_true (eq_true hd)]
    exact Part.get_mem hd
  have hstep : Computable stepR :=
    foldS_primrec.to_comp.comp (comp_list_map (.s, .s) hrow)
  have hfin : Computable fin0 :=
    foldS_primrec.to_comp.comp (comp_list_map (.s, .s)
      (Computable.cond (btD_computable hBT) (Computable.const _) (Computable.const _)))
  have hlv : Computable₂ lvR := by
    have h : Computable fun q : List PP × ℕ =>
        Nat.rec (motive := fun _ => Option (List PP)) (some q.1) (fun _ IH => IH.bind stepR) q.2 :=
      Computable.nat_rec Computable.snd (Computable.option_some.comp Computable.fst)
        (Computable.option_bind (Computable.snd.comp Computable.snd)
          (hstep.comp Computable.snd).to₂).to₂
    exact h
  refine ComputablePred.computable_iff.2 ⟨fun p => ((lvR [p.2] p.1).bind fin0).isSome, ?_, ?_⟩
  · exact Primrec.option_isSome.to_comp.comp (Computable.option_bind
      (hlv.comp (Computable.list_cons.comp Computable.snd (Computable.const [])) Computable.fst)
      (hfin.comp Computable.snd).to₂)
  · funext p
    have := all_lev_iff hhalt p.1 [p.2]
    simp only [List.mem_singleton, forall_eq] at this
    rw [this, Option.isSome_iff_exists]

theorem goal_of_obligations (hBT : REPred fun p : STerm × STerm => BT p.1 p.2)
    (hhalt : ∀ a b, Halts (initB a) (initB b)) (hcore : ∀ a b, E a b → Conv a b) : Goal :=
  goal_of_levels (lev_computable (ComputablePred.computable_iff_re_compl_re'.2 ⟨hBT, not_BT_re⟩) hhalt)
    hcore

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem

theorem row_halts (H4 : HNoUnary) (a b : STerm) : Halts (initB a) (initB b) :=
  halts_init subdiv pairUp side H4 a b

theorem goal_of_obligations' (hBT : REPred fun p : STerm × STerm => BT p.1 p.2)
    (H4 : HNoUnary) (hcore : ∀ a b, E a b → Conv a b) : Goal :=
  goal_of_obligations hBT (row_halts H4) hcore

theorem row_halts' (HT : HTower) (a b : STerm) : Halts (initB a) (initB b) :=
  row_halts (noUnary_of_tower HT) a b

theorem goal_of_obligations'' (hBT : REPred fun p : STerm × STerm => BT p.1 p.2)
    (HT : HTower) (hcore : ∀ a b, E a b → Conv a b) : Goal :=
  goal_of_obligations' hBT (noUnary_of_tower HT) hcore

theorem rowHalts (a b : STerm) : Halts (initB a) (initB b) := row_halts noUnary a b

theorem goal_of_AC (hBT : REPred fun p : STerm × STerm => BT p.1 p.2)
    (hcore : ∀ a b, E a b → Conv a b) : Goal :=
  goal_of_obligations hBT rowHalts hcore

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem hl_conv {a a' : STerm} (h : Conv a a') (ha : HL a) : HL a' := by
  rintro ⟨W, hW⟩
  obtain ⟨V, hV, -⟩ := heval_conv h.symm hW
  exact ha ⟨V, hV⟩

theorem heval_conv_un {a a' x : STerm} (h : Conv a a') (ha : HEval a (.app .s x)) :
    ∃ x', HEval a' (.app .s x') ∧ Conv x x' := by
  obtain ⟨W, hW, hc⟩ := heval_conv h ha
  rcases conv_headRel ha.isHead hW.isHead hc with ⟨e, -⟩ | ⟨x0, x', e1, rfl, h3⟩ |
    ⟨x0, y0, x', y', e1, -, -, -⟩
  · cases e
  · cases e1; exact ⟨x', hW, h3⟩
  · cases e1

theorem heval_conv_bin {a a' x y : STerm} (h : Conv a a') (ha : HEval a (.app (.app .s x) y)) :
    ∃ x' y', HEval a' (.app (.app .s x') y') ∧ Conv x x' ∧ Conv y y' := by
  obtain ⟨W, hW, hc⟩ := heval_conv h ha
  rcases conv_headRel ha.isHead hW.isHead hc with ⟨e, -⟩ | ⟨x0, x', e1, -, -⟩ |
    ⟨x0, y0, x', y', e1, rfl, h3, h4⟩
  · cases e
  · cases e1
  · cases e1; exact ⟨x', y', hW, h3, h4⟩

theorem heval_conv_s {a a' : STerm} (h : Conv a a') (ha : HEval a .s) : a' = .s := by
  have := heval_to_s ha
  subst this
  exact (conv_s_iff.1 h.symm)

def PfD : ℕ → STerm → STerm → Prop
  | 0, a, b => Conv a b ∨ (HL a ∧ HL b)
  | n + 1, a, b => (Conv a b ∨ (HL a ∧ HL b)) ∨
      (∃ x x', HEval a (.app .s x) ∧ HEval b (.app .s x') ∧ PfD n x x') ∨
      (∃ x y x' y', HEval a (.app (.app .s x) y) ∧ HEval b (.app (.app .s x') y') ∧
        PfD n x x' ∧ PfD n y y')

def Pfin (a b : STerm) : Prop := ∃ n, PfD n a b

theorem PfD_zero {n : ℕ} {a b : STerm} (h : PfD 0 a b) : PfD n a b := by
  cases n with
  | zero => exact h
  | succ n => exact Or.inl h

theorem PfD_succ : ∀ (n : ℕ) {a b : STerm}, PfD n a b → PfD (n + 1) a b
  | 0, _, _, h => Or.inl h
  | n + 1, _, _, h => by
    rcases h with h | ⟨x, x', h1, h2, h3⟩ | ⟨x, y, x', y', h1, h2, h3, h4⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨x, x', h1, h2, PfD_succ n h3⟩)
    · exact Or.inr (Or.inr ⟨x, y, x', y', h1, h2, PfD_succ n h3, PfD_succ n h4⟩)

theorem PfD_le {n m : ℕ} (hnm : n ≤ m) {a b : STerm} (h : PfD n a b) : PfD m a b := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact PfD_succ _ ih

theorem Pfin.conv {a b : STerm} (h : Conv a b) : Pfin a b := ⟨0, Or.inl h⟩

theorem Pfin.refl (a : STerm) : Pfin a a := .conv (.refl a)

theorem Pfin.hl {a b : STerm} (ha : HL a) (hb : HL b) : Pfin a b := ⟨0, Or.inr ⟨ha, hb⟩⟩

theorem Pfin.un {a b x x' : STerm} (ha : HEval a (.app .s x)) (hb : HEval b (.app .s x'))
    (h : Pfin x x') : Pfin a b := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + 1, Or.inr (Or.inl ⟨x, x', ha, hb, h⟩)⟩

theorem Pfin.bin {a b x y x' y' : STerm} (ha : HEval a (.app (.app .s x) y))
    (hb : HEval b (.app (.app .s x') y')) (h1 : Pfin x x') (h2 : Pfin y y') : Pfin a b := by
  obtain ⟨n, h1⟩ := h1
  obtain ⟨m, h2⟩ := h2
  exact ⟨max n m + 1, Or.inr (Or.inr ⟨x, y, x', y', ha, hb, PfD_le (le_max_left n m) h1,
    PfD_le (le_max_right n m) h2⟩)⟩

theorem PfD_symm : ∀ (n : ℕ) {a b : STerm}, PfD n a b → PfD n b a
  | 0, _, _, h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩)
  | n + 1, _, _, h => by
    rcases h with h | ⟨x, x', h1, h2, h3⟩ | ⟨x, y, x', y', h1, h2, h3, h4⟩
    · exact Or.inl (PfD_symm 0 h)
    · exact Or.inr (Or.inl ⟨x', x, h2, h1, PfD_symm n h3⟩)
    · exact Or.inr (Or.inr ⟨x', y', x, y, h2, h1, PfD_symm n h3, PfD_symm n h4⟩)

theorem Pfin.symm {a b : STerm} (h : Pfin a b) : Pfin b a := h.imp fun n => PfD_symm n

theorem PfD_conv_left : ∀ (n : ℕ) {a a' b : STerm}, Conv a a' → PfD n a b → PfD n a' b
  | 0, _, _, _, hc, h => h.elim (fun h => Or.inl (hc.symm.trans h))
      (fun h => Or.inr ⟨hl_conv hc h.1, h.2⟩)
  | n + 1, _, _, _, hc, h => by
    rcases h with h | ⟨x, x', h1, h2, h3⟩ | ⟨x, y, x', y', h1, h2, h3, h4⟩
    · exact Or.inl (PfD_conv_left 0 hc h)
    · obtain ⟨x0, h0, hx⟩ := heval_conv_un hc h1
      exact Or.inr (Or.inl ⟨x0, x', h0, h2, PfD_conv_left n hx h3⟩)
    · obtain ⟨x0, y0, h0, hx, hy⟩ := heval_conv_bin hc h1
      exact Or.inr (Or.inr ⟨x0, y0, x', y', h0, h2, PfD_conv_left n hx h3, PfD_conv_left n hy h4⟩)

theorem Pfin.conv_left {a a' b : STerm} (hc : Conv a a') (h : Pfin a b) : Pfin a' b :=
  h.imp fun n => PfD_conv_left n hc

theorem Pfin.conv_right {a b b' : STerm} (hc : Conv b b') (h : Pfin a b) : Pfin a b' :=
  (h.symm.conv_left hc).symm

theorem BT_of_hl {a b : STerm} (ha : HL a) (hb : HL b) : BT a b
  | 0 => trivial
  | _ + 1 => Or.inl ⟨ha, hb⟩

theorem BT_of_un {a b x x' : STerm} (ha : HEval a (.app .s x)) (hb : HEval b (.app .s x'))
    (h : BT x x') : BT a b
  | 0 => trivial
  | n + 1 => Or.inr (Or.inr (Or.inl ⟨x, x', ha, hb, h n⟩))

theorem BT_of_bin {a b x y x' y' : STerm} (ha : HEval a (.app (.app .s x) y))
    (hb : HEval b (.app (.app .s x') y')) (h1 : BT x x') (h2 : BT y y') : BT a b
  | 0 => trivial
  | n + 1 => Or.inr (Or.inr (Or.inr ⟨x, y, x', y', ha, hb, h1 n, h2 n⟩))

theorem PfD_BT : ∀ (n : ℕ) {a b : STerm}, PfD n a b → BT a b
  | 0, _, _, h => h.elim conv_BT (fun h => BT_of_hl h.1 h.2)
  | n + 1, _, _, h => by
    rcases h with h | ⟨x, x', h1, h2, h3⟩ | ⟨x, y, x', y', h1, h2, h3, h4⟩
    · exact PfD_BT 0 h
    · exact BT_of_un h1 h2 (PfD_BT n h3)
    · exact BT_of_bin h1 h2 (PfD_BT n h3) (PfD_BT n h4)

theorem Pfin.bt {a b : STerm} (h : Pfin a b) : BT a b := PfD_BT h.choose h.choose_spec

inductive FT : STerm → Prop
  | hl {t : STerm} : HL t → FT t
  | s {t : STerm} : HEval t .s → FT t
  | un {t x : STerm} : HEval t (.app .s x) → FT x → FT t
  | bin {t x y : STerm} : HEval t (.app (.app .s x) y) → FT x → FT y → FT t

theorem FT.pfin {a : STerm} (h : FT a) : ∀ {b : STerm}, BT a b → Pfin a b := by
  induction h with
  | hl ha => exact fun hb => .hl ha (BT_none hb ha)
  | s ha =>
    intro b hb
    have e1 := heval_to_s ha
    have e2 := heval_to_s (BT_s hb ha)
    subst e1; subst e2
    exact .refl _
  | un ha _ ih =>
    intro b hb
    obtain ⟨x', hb', hx⟩ := BT_un hb ha
    exact .un ha hb' (ih hx)
  | bin ha _ _ ih1 ih2 =>
    intro b hb
    obtain ⟨x', y', hb', hx, hy⟩ := BT_bin hb ha
    exact .bin ha hb' (ih1 hx) (ih2 hy)

theorem FT.bt {a : STerm} (h : FT a) : ∀ {b : STerm}, BT a b → FT b := by
  induction h with
  | hl ha => exact fun hb => .hl (BT_none hb ha)
  | s ha => exact fun hb => .s (BT_s hb ha)
  | un ha _ ih =>
    intro b hb
    obtain ⟨x', hb', hx⟩ := BT_un hb ha
    exact .un hb' (ih hx)
  | bin ha _ _ ih1 ih2 =>
    intro b hb
    obtain ⟨x', y', hb', hx, hy⟩ := BT_bin hb ha
    exact .bin hb' (ih1 hx) (ih2 hy)

theorem FT.conv {a b : STerm} (h : FT a) (hc : Conv a b) : FT b := h.bt (conv_BT hc)

inductive Nrm : STerm → Prop
  | s : Nrm .s
  | un {x : STerm} : Nrm x → Nrm (.app .s x)
  | bin {x y : STerm} : Nrm x → Nrm y → Nrm (.app (.app .s x) y)

theorem Nrm.ft {t : STerm} (h : Nrm t) : FT t := by
  induction h with
  | s => exact .s .s
  | un _ ih => exact .un (heval_head (Or.inr (Or.inl ⟨_, rfl⟩))) ih
  | bin _ _ ih1 ih2 => exact .bin (heval_head (Or.inr (Or.inr ⟨_, _, rfl⟩))) ih1 ih2

theorem Nrm.isHead {t : STerm} (h : Nrm t) : IsHead t := by
  cases h with
  | s => exact Or.inl rfl
  | un _ => exact Or.inr (Or.inl ⟨_, rfl⟩)
  | bin _ _ => exact Or.inr (Or.inr ⟨_, _, rfl⟩)

theorem Nrm.bt_eq {a : STerm} (h : Nrm a) : ∀ {b : STerm}, Nrm b → BT a b → a = b := by
  induction h with
  | s => intro b _ hb; exact (heval_to_s (BT_s hb .s)).symm
  | @un x _ ih =>
    intro b hbn hb
    obtain ⟨x', h1, h2⟩ := BT_un hb (heval_head (Or.inr (Or.inl ⟨x, rfl⟩)))
    have e := HEval.deterministic (heval_head hbn.isHead) h1
    subst e
    cases hbn with
    | un hx' => rw [ih hx' h2]
  | @bin x y _ _ ih1 ih2 =>
    intro b hbn hb
    obtain ⟨x', y', h1, h2, h3⟩ := BT_bin hb (heval_head (Or.inr (Or.inr ⟨x, y, rfl⟩)))
    have e := HEval.deterministic (heval_head hbn.isHead) h1
    subst e
    cases hbn with
    | bin hx' hy' => rw [ih1 hx' h2, ih2 hy' h3]

theorem Nrm.tower : ∀ k, Nrm (tower k)
  | 0 => .s
  | k + 1 => .un (Nrm.tower k)

theorem Chain.nrm {p : STerm} (h : Chain p) : Nrm p := by
  induction h with
  | base h d => exact .bin (.tower _) (.tower _)
  | pre h _ ih => exact .bin (.tower _) ih

def Gap (a b : STerm) : Prop := BT a b ∧ ¬ Pfin a b

theorem Gap.symm {a b : STerm} (h : Gap a b) : Gap b a := ⟨h.1.symm, fun h' => h.2 h'.symm⟩

theorem Gap.conv_left {a a' b : STerm} (hc : Conv a a') (h : Gap a b) : Gap a' b :=
  ⟨(conv_BT hc).symm.trans h.1, fun h' => h.2 (h'.conv_left hc.symm)⟩

theorem Gap.conv_right {a b b' : STerm} (hc : Conv b b') (h : Gap a b) : Gap a b' :=
  (h.symm.conv_left hc).symm

theorem FT.not_gap {a b : STerm} (h : FT a) (hg : Gap a b) : False := hg.2 (h.pfin hg.1)

theorem Gap.not_ft {a b : STerm} (hg : Gap a b) : ¬ FT a := fun h => h.not_gap hg

theorem Gap.not_ft' {a b : STerm} (hg : Gap a b) : ¬ FT b := hg.symm.not_ft

theorem gap_un {a b x x' : STerm} (hg : Gap a b) (ha : HEval a (.app .s x))
    (hb : HEval b (.app .s x')) : Gap x x' := by
  obtain ⟨x'', hb', hx⟩ := BT_un hg.1 ha
  cases HEval.deterministic hb hb'
  exact ⟨hx, fun h => hg.2 (.un ha hb h)⟩

theorem gap_bin {a b x y x' y' : STerm} (hg : Gap a b) (ha : HEval a (.app (.app .s x) y))
    (hb : HEval b (.app (.app .s x') y')) : Gap x x' ∨ Gap y y' := by
  obtain ⟨hx, hy⟩ := BT_bin' hg.1 ha hb
  by_contra hn
  simp only [not_or] at hn
  have h1 : Pfin x x' := by by_contra h; exact hn.1 ⟨hx, h⟩
  have h2 : Pfin y y' := by by_contra h; exact hn.2 ⟨hy, h⟩
  exact hg.2 (.bin ha hb h1 h2)

theorem BT_un_bin {a b x x' y' : STerm} (h : BT a b) (ha : HEval a (.app .s x))
    (hb : HEval b (.app (.app .s x') y')) : False := by
  obtain ⟨x'', hb', -⟩ := BT_un h ha
  cases HEval.deterministic hb hb'

theorem gap_head {a b : STerm} (hg : Gap a b) :
    (∃ x x', HEval a (.app .s x) ∧ HEval b (.app .s x') ∧ Gap x x') ∨
    (∃ x y x' y', HEval a (.app (.app .s x) y) ∧ HEval b (.app (.app .s x') y') ∧
      (Gap x x' ∨ Gap y y')) := by
  by_cases ha : HasHead a
  · obtain ⟨V, hV⟩ := ha
    rcases hV.isHead with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
    · exact absurd (FT.s hV) hg.not_ft
    · obtain ⟨x', hb, -⟩ := BT_un hg.1 hV
      exact Or.inl ⟨x, x', hV, hb, gap_un hg hV hb⟩
    · obtain ⟨x', y', hb, -⟩ := BT_bin hg.1 hV
      exact Or.inr ⟨x, y, x', y', hV, hb, gap_bin hg hV hb⟩
  · exact absurd (FT.hl ha) hg.not_ft

inductive Pass (v : STerm) (D : STerm → Prop) : STerm → Prop
  | fin {t : STerm} : FT t → Pass v D t
  | tgt : Pass v D v
  | conv {t t' : STerm} : Conv t t' → Pass v D t' → Pass v D t
  | un {t x : STerm} : HEval t (.app .s x) → Pass v D x → Pass v D t
  | bin {t x y : STerm} : HEval t (.app (.app .s x) y) → D x → Pass v D x → Pass v D y → Pass v D t

theorem Pass.mono {v : STerm} {D D' : STerm → Prop} (hD : ∀ x, D x → D' x) {t : STerm}
    (h : Pass v D t) : Pass v D' t := by
  induction h with
  | fin h => exact .fin h
  | tgt => exact .tgt
  | conv hc _ ih => exact .conv hc ih
  | un h1 _ ih => exact .un h1 ih
  | bin h1 h2 _ _ ih1 ih2 => exact .bin h1 (hD _ h2) ih1 ih2

theorem Pass.comp {v w : STerm} {D : STerm → Prop} {t : STerm} (h : Pass v D t)
    (h' : Pass w D v) : Pass w D t := by
  induction h with
  | fin h => exact .fin h
  | tgt => exact h'
  | conv hc _ ih => exact .conv hc ih
  | un h1 _ ih => exact .un h1 ih
  | bin h1 h2 _ _ ih1 ih2 => exact .bin h1 h2 ih1 ih2

theorem Pass.ft {v : STerm} {D : STerm → Prop} {t : STerm} (h : Pass v D t) (hv : FT v) : FT t := by
  induction h with
  | fin h => exact h
  | tgt => exact hv
  | conv hc _ ih => exact ih.conv hc.symm
  | un h1 _ ih => exact .un h1 ih
  | bin h1 _ _ _ ih1 ih2 => exact .bin h1 ih1 ih2

def DispLe (q x : STerm) : Prop := ∀ c, Chain c → BT x c → c = q

def Quiet (x : STerm) : Prop := ∀ c, Chain c → ¬ BT x c

theorem Quiet.dispLe {x : STerm} (h : Quiet x) (q : STerm) : DispLe q x :=
  fun c hc hb => absurd hb (h c hc)

theorem pass_core {v q : STerm}
    (hv : ∀ t x y, HEval t (.app (.app .s x) y) → DispLe q x → ¬ BT t v)
    (hv1 : ∀ t x, HEval t (.app .s x) → ¬ BT t v) {u : STerm} (hu : Pass v (DispLe q) u) :
    ∀ {w : STerm}, Pass v (DispLe q) w → ¬ Gap u w := by
  induction hu with
  | fin h => exact fun _ hg => h.not_gap hg
  | conv hc _ ih => exact fun hw hg => ih hw (hg.conv_left hc)
  | tgt =>
    intro w hw
    induction hw with
    | fin h => exact fun hg => h.not_gap hg.symm
    | tgt => exact fun hg => hg.2 (.refl _)
    | conv hc _ ih => exact fun hg => ih (hg.conv_right hc)
    | un ht _ _ => exact fun hg => hv1 _ _ ht hg.1.symm
    | bin ht hd _ _ _ _ => exact fun hg => hv _ _ _ ht hd hg.1.symm
  | @un t x ht _ ihx =>
    intro w hw
    induction hw with
    | fin h => exact fun hg => h.not_gap hg.symm
    | tgt => exact fun hg => hv1 _ _ ht hg.1
    | conv hc _ ih => exact fun hg => ih (hg.conv_right hc)
    | un ht' hx' _ => exact fun hg => ihx hx' (gap_un hg ht ht')
    | bin ht' _ _ _ _ _ => exact fun hg => BT_un_bin hg.1 ht ht'
  | @bin t x y ht hd _ _ ihx ihy =>
    intro w hw
    induction hw with
    | fin h => exact fun hg => h.not_gap hg.symm
    | tgt => exact fun hg => hv _ _ _ ht hd hg.1
    | conv hc _ ih => exact fun hg => ih (hg.conv_right hc)
    | un ht' _ _ => exact fun hg => BT_un_bin hg.1.symm ht' ht
    | bin ht' _ hx' hy' _ _ =>
      intro hg
      rcases gap_bin hg ht ht' with h | h
      · exact ihx hx' h
      · exact ihy hy' h

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

inductive CH : Type
  | base (h d : ℕ) : CH
  | pre (h : ℕ) (b : CH) : CH

namespace CH

def term : CH → STerm
  | base h d => .app (.app .s (tower (h + 1))) (tower (d + 1))
  | pre h b => .app (.app .s (tower h)) b.term

def dd : CH → ℕ
  | base _ d => d
  | pre _ b => b.dd

def del : CH → Bool
  | base 0 _ => true
  | base (_ + 1) _ => false
  | pre 0 _ => true
  | pre 1 b => b.del
  | pre (_ + 2) _ => false

def gate : CH → Bool → Bool
  | base 0 _, _ => true
  | base 1 _, _ => true
  | base 2 0, _ => true
  | base 2 1, e => e
  | base 2 (_ + 2), _ => false
  | base (_ + 3) _, _ => false
  | pre 0 b, e => b.gate e
  | pre 1 b, e => b.gate e
  | pre 2 b, e => e && b.gate e
  | pre (_ + 3) _, _ => false

def inner0 : CH → Bool
  | base 0 _ => true
  | base (_ + 1) _ => false
  | pre _ b => b.inner0

def g (p : CH) : CH := pre p.dd p

def bend (p : CH) (z : STerm) : STerm :=
  if p.inner0 then .app (base 0 p.dd).term z else .app z (.app (tower (p.dd + 1)) z)

def vtop : CH → CH
  | pre 1 b => b.vtop
  | base h d => base h d
  | pre 0 b => pre 0 b
  | pre (h + 2) b => pre (h + 2) b

theorem chain : ∀ c : CH, Chain c.term
  | base h d => Chain.base h d
  | pre h b => Chain.pre h b.chain

theorem nrm (c : CH) : Nrm c.term := c.chain.nrm

theorem term_ne_s (c : CH) : c.term ≠ .s := by cases c <;> simp [term]

theorem wide (c : CH) : ¬ IsTower c.term := by
  cases c <;> exact wide_app_left (by simp)

theorem app_wide (c : CH) (z : STerm) : ¬ IsTower (.app c.term z) := wide_app_left c.term_ne_s

theorem shape (c : CH) : ∃ k y, c.term = .app (.app .s (tower k)) y := by
  cases c with
  | base h d => exact ⟨_, _, rfl⟩
  | pre h b => exact ⟨_, _, rfl⟩

theorem heval_base (h d : ℕ) (z : STerm) :
    HEval (.app (base h d).term z) (.app (.app .s (qseq z (.app (tower (d + 1)) z) (h + 1)))
      (qseq z (.app (tower (d + 1)) z) (h + 2))) := heval_tower (h + 1) (tower (d + 1)) z

theorem heval_pre (h : ℕ) (b : CH) (z : STerm) :
    HEval (.app (pre h b).term z) (.app (.app .s (qseq z (.app b.term z) h))
      (qseq z (.app b.term z) (h + 1))) := heval_tower h b.term z

theorem dull (c : CH) {z : STerm} (hz : ¬ IsTower z) : ¬ Ready (.app c.term z) := by
  cases c with
  | base h d => exact dull_of_wide_head (heval_base h d z) (qseq_wide hz (h + 1))
  | pre h b => exact dull_of_wide_head (heval_pre h b z) (qseq_wide hz h)

theorem g_term (p : CH) : p.g.term = .app (tower (p.dd + 1)) p.term := rfl

theorem g_dd (p : CH) : p.g.dd = p.dd := rfl

theorem g_inner0 (p : CH) : p.g.inner0 = p.inner0 := rfl

theorem vtop_inner0 : ∀ p : CH, p.vtop.inner0 = p.inner0
  | pre 1 b => by rw [vtop, vtop_inner0 b]; rfl
  | base _ _ => rfl
  | pre 0 _ => rfl
  | pre (_ + 2) _ => rfl

theorem vtop_dd : ∀ p : CH, p.vtop.dd = p.dd
  | pre 1 b => by rw [vtop, vtop_dd b]; rfl
  | base _ _ => rfl
  | pre 0 _ => rfl
  | pre (_ + 2) _ => rfl

theorem vtop_del : ∀ p : CH, p.vtop.del = p.del
  | pre 1 b => by rw [vtop, vtop_del b]; rfl
  | base _ _ => rfl
  | pre 0 _ => rfl
  | pre (_ + 2) _ => rfl

theorem vtop_ne : ∀ (p b : CH), p.vtop ≠ pre 1 b
  | pre 1 b', b => by rw [vtop]; exact vtop_ne b' b
  | base _ _, _ => by simp [vtop]
  | pre 0 _, _ => by simp [vtop]
  | pre (_ + 2) _, _ => by simp [vtop]

theorem vtop_pre0 (p : CH) (h1 : p.del = true) (h2 : p.inner0 = false) :
    ∃ b', p.vtop = pre 0 b' := by
  have e1 := vtop_del p
  have e2 := vtop_inner0 p
  have e3 := vtop_ne p
  generalize p.vtop = c at e1 e2 e3
  rcases c with ⟨_ | h, d⟩ | ⟨_ | _ | h, b⟩
  · simp [inner0] at e2; rw [h2] at e2; exact absurd e2 (by simp)
  · simp [del] at e1; rw [h1] at e1; exact absurd e1 (by simp)
  · exact ⟨b, rfl⟩
  · exact absurd rfl (e3 b)
  · simp [del] at e1; rw [h1] at e1; exact absurd e1 (by simp)

end CH

theorem chain_CH {p : STerm} (h : Chain p) : ∃ c : CH, c.term = p := by
  induction h with
  | base h d => exact ⟨.base h d, rfl⟩
  | pre h _ ih =>
    obtain ⟨c, rfl⟩ := ih
    exact ⟨.pre h c, rfl⟩

theorem bt_tower : ∀ (k : ℕ) {x : STerm}, BT x (tower k) → x = tower k
  | 0, _, h => heval_to_s (BT_s h.symm .s)
  | k + 1, _, h => by
    obtain ⟨x', hx, hb⟩ := BT_un h.symm (heval_Sb (tower k))
    rw [heval_to_Sx hx x' rfl, bt_tower k hb.symm]
    rfl

theorem ready_of_bt_chain {x c : STerm} (hc : Chain c) (h : BT x c) : Ready x := by
  obtain ⟨c', rfl⟩ := chain_CH hc
  obtain ⟨k, y, e⟩ := c'.shape
  rw [e] at h
  obtain ⟨x1, y1, hx, h1, -⟩ := BT_bin h.symm (heval_lit _ _)
  rw [bt_tower k h1.symm] at hx
  exact Or.inr (Or.inr ⟨k, y1, hx⟩)

theorem quiet_of_dull {x : STerm} (hx : ¬ Ready x) : Quiet x :=
  fun _ hc hb => hx (ready_of_bt_chain hc hb)

theorem quiet_of_tower {x : STerm} (hx : IsTower x) : Quiet x := by
  intro c hc hb
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := chain_CH hc
  exact c'.wide ⟨k, (Nrm.bt_eq (Nrm.tower k) c'.nrm hb).symm⟩

theorem quiet_Tv {d : ℕ} {v : STerm} (hw : ¬ IsTower v) (hd : ¬ Ready v) :
    Quiet (.app (tower (d + 1)) v) := by
  intro c hc hb
  obtain ⟨c', rfl⟩ := chain_CH hc
  cases c' with
  | base h d' =>
    have hb' := BT_bin' hb (heval_lit (tower d) v) (heval_lit (tower (h + 1)) (tower (d' + 1)))
    exact hw ⟨_, bt_tower _ hb'.2⟩
  | pre h b =>
    have hb' := BT_bin' hb (heval_lit (tower d) v) (heval_lit (tower h) b.term)
    exact hd (ready_of_bt_chain b.chain hb'.2)

theorem dispLe_self (c : CH) : DispLe c.term c.term :=
  fun _ hc hb => (Nrm.bt_eq c.nrm hc.nrm hb).symm

theorem quiet_dispLe (q : STerm) {t v : STerm} (h : Pass v Quiet t) : Pass v (DispLe q) t :=
  h.mono fun _ hx => hx.dispLe q

theorem hl_two_step {a c : STerm} {r : ℕ} (h1 : HL (qseq a c r)) (h2 : HL (qseq a c (r + 1))) :
    ∀ j, HL (qseq a c (r + j)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => exact h1
    | 1 => exact h2
    | j + 2 => exact HL.app (ih j (by omega)) _

theorem one (c : CH) {v : STerm} (hw : ¬ IsTower v) (hd : ¬ Ready v) :
    Pass v Quiet (.app c.term v) ∧ (c.del = false → FT (.app c.term v)) := by
  induction c with
  | base h d =>
    have hq1w : ¬ IsTower (.app (tower (d + 1)) v) := wide_app hw
    have hq2 : HL (.app v (.app (tower (d + 1)) v)) := hl_of_dull hd hq1w
    have hQ := qseq_hl hq2 (hl_of_dull hd hq2.wide)
    have hh3 := heval_tower d v (.app v (.app (tower (d + 1)) v))
    have hq3 : FT (qseq v (.app (tower (d + 1)) v) 3) := .bin hh3 (.hl (hQ d)) (.hl (hQ (d + 1)))
    have hq4 : HL (qseq v (.app (tower (d + 1)) v) 4) := HL.app hq2 _
    have hq5 : HL (qseq v (.app (tower (d + 1)) v) 5) := by
      rintro ⟨V, hV⟩
      exact HL.app (HL.app (hQ d) _) _ ⟨V, (jump_iff hh3).1 hV⟩
    have hge := hl_two_step hq4 hq5
    have hft : ∀ r, FT (qseq v (.app (tower (d + 1)) v) (r + 3)) := by
      intro r
      cases r with
      | zero => exact hq3
      | succ r => exact .hl (by have := hge r; rwa [show 4 + r = r + 1 + 3 by omega] at this)
    cases h with
    | zero =>
      refine ⟨.bin (CH.heval_base 0 d v) (quiet_Tv hw hd) ?_ (.fin (.hl hq2)), fun h => by
        simp [CH.del] at h⟩
      exact .bin (heval_lit _ _) (quiet_of_tower ⟨d, rfl⟩) (.fin (Nrm.tower d).ft) .tgt
    | succ h =>
      have hF : FT (.app (CH.base (h + 1) d).term v) := by
        have := CH.heval_base (h + 1) d v
        refine .bin this ?_ ?_
        · cases h with
          | zero => exact .hl hq2
          | succ h => exact hft h
        · exact hft h
      exact ⟨.fin hF, fun _ => hF⟩
  | pre h b ih =>
    have hq1d : ¬ Ready (.app b.term v) := b.dull hw
    have hq1w : ¬ IsTower (.app b.term v) := b.app_wide v
    have hq2 : HL (qseq v (.app b.term v) 2) := hl_of_dull hd hq1w
    have hq3 : HL (qseq v (.app b.term v) 3) := hl_of_dull hq1d hq2.wide
    have hge := hl_two_step hq2 hq3
    match h with
    | 0 =>
      exact ⟨.bin (CH.heval_pre 0 b v) (quiet_of_dull hd) .tgt ih.1, fun h => by simp [CH.del] at h⟩
    | 1 =>
      refine ⟨.bin (CH.heval_pre 1 b v) (quiet_of_dull hq1d) ih.1 (.fin (.hl hq2)), fun h => ?_⟩
      exact .bin (CH.heval_pre 1 b v) (ih.2 h) (.hl hq2)
    | h + 2 =>
      have hF : FT (.app (CH.pre (h + 2) b).term v) := by
        refine .bin (CH.heval_pre (h + 2) b v) (.hl ?_) (.hl ?_)
        · have := hge h; rwa [Nat.add_comm] at this
        · have := hge (h + 1); rwa [show 2 + (h + 1) = h + 2 + 1 by omega] at this
      exact ⟨.fin hF, fun _ => hF⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem two (p z : CH) :
    Pass (p.bend z.term) (DispLe z.term) (.app p.term z.term) ∧
      (p.gate z.del = false → FT (.app p.term z.term)) := by
  induction p with
  | base h d =>

    have hq1w : ¬ IsTower (.app (tower (d + 1)) z.term) := (CH.pre d z).wide
    have hq2d : ¬ Ready (.app z.term (.app (tower (d + 1)) z.term)) := z.dull hq1w
    have hq2w : ¬ IsTower (.app z.term (.app (tower (d + 1)) z.term)) := z.app_wide _
    obtain ⟨P1, F1⟩ := one z hq2w hq2d
    have hQ1d := z.dull hq2w
    have hQ2 : HL (qseq (.app z.term (.app (tower (d + 1)) z.term))
        (.app z.term (.app z.term (.app (tower (d + 1)) z.term))) 2) :=
      hl_of_dull hq2d (z.app_wide _)
    have hQ3 : HL (qseq (.app z.term (.app (tower (d + 1)) z.term))
        (.app z.term (.app z.term (.app (tower (d + 1)) z.term))) 3) :=
      hl_of_dull hQ1d hQ2.wide
    have hQge := hl_two_step hQ2 hQ3
    have QD : ∀ r, ¬ Ready (qseq (.app z.term (.app (tower (d + 1)) z.term))
        (.app z.term (.app z.term (.app (tower (d + 1)) z.term))) r) ∧
        Pass (.app z.term (.app (tower (d + 1)) z.term)) Quiet
          (qseq (.app z.term (.app (tower (d + 1)) z.term))
            (.app z.term (.app z.term (.app (tower (d + 1)) z.term))) r) := by
      intro r
      match r with
      | 0 => exact ⟨hq2d, .tgt⟩
      | 1 => exact ⟨hQ1d, P1⟩
      | r + 2 =>
        have := hQge r
        rw [show 2 + r = r + 2 by omega] at this
        exact ⟨this.dull, .fin (.hl this)⟩
    have hh3 := heval_tower d z.term (.app z.term (.app (tower (d + 1)) z.term))
    have hq3 : Pass (.app z.term (.app (tower (d + 1)) z.term)) (DispLe z.term)
        (qseq z.term (.app (tower (d + 1)) z.term) 3) :=
      .bin hh3 ((quiet_of_dull (QD d).1).dispLe _) (quiet_dispLe _ (QD d).2)
        (quiet_dispLe _ (QD (d + 1)).2)
    have hq3d : ¬ Ready (qseq z.term (.app (tower (d + 1)) z.term) 3) :=
      dull_of_wide_head hh3 (dull_wide (QD d).1)
    have hq3w : ¬ IsTower (qseq z.term (.app (tower (d + 1)) z.term) 3) :=
      wide_app_left (by simp [qseq])
    have hq4 : HL (qseq z.term (.app (tower (d + 1)) z.term) 4) := hl_of_dull hq2d hq3w
    have hq5 : HL (qseq z.term (.app (tower (d + 1)) z.term) 5) := by
      rintro ⟨V, hV⟩
      exact HL.app (hl_of_dull (QD d).1 hq4.wide) _ ⟨V, (jump_iff hh3).1 hV⟩
    have hge := hl_two_step hq4 hq5
    match h with
    | 0 =>
      refine ⟨?_, fun h => by simp [CH.gate] at h⟩
      have e : (CH.base 0 d).bend z.term = .app (CH.base 0 d).term z.term := by
        simp [CH.bend, CH.inner0, CH.dd]
      rw [e]
      exact .tgt
    | 1 =>
      refine ⟨?_, fun h => by simp [CH.gate] at h⟩
      have e : (CH.base 1 d).bend z.term = .app z.term (.app (tower (d + 1)) z.term) := by
        simp [CH.bend, CH.inner0, CH.dd]
      rw [e]
      exact .bin (CH.heval_base 1 d z.term) (quiet_of_dull hq2d |>.dispLe _) .tgt hq3
    | 2 =>
      have e : (CH.base 2 d).bend z.term = .app z.term (.app (tower (d + 1)) z.term) := by
        simp [CH.bend, CH.inner0, CH.dd]
      rw [e]
      refine ⟨.bin (CH.heval_base 2 d z.term) (quiet_of_dull hq3d |>.dispLe _) hq3
        (.fin (.hl hq4)), fun hg => ?_⟩
      refine .bin (CH.heval_base 2 d z.term) ?_ (.hl hq4)
      obtain _ | _ | d := d
      · simp [CH.gate] at hg
      · simp [CH.gate] at hg
        exact .bin hh3 (F1 hg) (.hl hQ2)
      · refine .bin hh3 (.hl ?_) (.hl ?_)
        · have := hQge d; rwa [show 2 + d = d + 2 by omega] at this
        · have := hQge (d + 1); rwa [show 2 + (d + 1) = d + 2 + 1 by omega] at this
    | h + 3 =>
      have hF : FT (.app (CH.base (h + 3) d).term z.term) := by
        refine .bin (CH.heval_base (h + 3) d z.term) (.hl ?_) (.hl ?_)
        · have := hge h; rwa [show 4 + h = h + 3 + 1 by omega] at this
        · have := hge (h + 1); rwa [show 4 + (h + 1) = h + 3 + 2 by omega] at this
      exact ⟨.fin hF, fun _ => hF⟩
  | pre h b ih =>
    have e : (CH.pre h b).bend z.term = b.bend z.term := rfl
    rw [e]
    have hq1d : ¬ Ready (.app b.term z.term) := b.dull z.wide
    have hq1w : ¬ IsTower (.app b.term z.term) := b.app_wide _
    obtain ⟨P1, F1⟩ := one z hq1w hq1d
    have hq2d : ¬ Ready (qseq z.term (.app b.term z.term) 2) := z.dull hq1w
    have hq3 : HL (qseq z.term (.app b.term z.term) 3) := hl_of_dull hq1d (z.app_wide _)
    have hq4 : HL (qseq z.term (.app b.term z.term) 4) := hl_of_dull hq2d hq3.wide
    have hge := hl_two_step hq3 hq4
    match h with
    | 0 =>
      refine ⟨.bin (CH.heval_pre 0 b z.term) (dispLe_self z) (.fin z.nrm.ft) ih.1, fun hg => ?_⟩
      exact .bin (CH.heval_pre 0 b z.term) z.nrm.ft (ih.2 hg)
    | 1 =>
      refine ⟨.bin (CH.heval_pre 1 b z.term) ((quiet_of_dull hq1d).dispLe _) ih.1
        ((quiet_dispLe _ P1).comp ih.1), fun hg => ?_⟩
      have h1 := ih.2 hg
      exact .bin (CH.heval_pre 1 b z.term) h1 (P1.ft h1)
    | 2 =>
      refine ⟨.bin (CH.heval_pre 2 b z.term) ((quiet_of_dull hq2d).dispLe _)
        ((quiet_dispLe _ P1).comp ih.1) (.fin (.hl hq3)), fun hg => ?_⟩
      refine .bin (CH.heval_pre 2 b z.term) ?_ (.hl hq3)
      simp only [CH.gate, Bool.and_eq_false_iff] at hg
      rcases hg with hg | hg
      · exact F1 hg
      · exact P1.ft (ih.2 hg)
    | h + 3 =>
      have hF : FT (.app (CH.pre (h + 3) b).term z.term) := by
        refine .bin (CH.heval_pre (h + 3) b z.term) (.hl ?_) (.hl ?_)
        · have := hge h; rwa [show 3 + h = h + 3 by omega] at this
        · have := hge (h + 1); rwa [show 3 + (h + 1) = h + 3 + 1 by omega] at this
      exact ⟨.fin hF, fun _ => hF⟩

theorem strip (p z : CH) : Pass (.app p.vtop.term z.term) Quiet (.app p.term z.term) := by
  induction p with
  | base h d => exact .tgt
  | pre h b ih =>
    match h with
    | 0 => exact .tgt
    | 1 =>
      show Pass (.app b.vtop.term z.term) Quiet _
      have hq1d : ¬ Ready (.app b.term z.term) := b.dull z.wide
      exact .bin (CH.heval_pre 1 b z.term) (quiet_of_dull hq1d) ih
        ((one z (b.app_wide _) hq1d).1.comp ih)
    | h + 2 => exact .tgt

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem tower_inj : ∀ {k k' : ℕ}, tower k = tower k' → k = k'
  | 0, 0, _ => rfl
  | k + 1, k' + 1, h => by
    have : tower k = tower k' := by injection h
    rw [tower_inj this]
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h

theorem tower_ne_chain (k : ℕ) (c : CH) : tower k ≠ c.term := fun h => c.wide ⟨k, h.symm⟩

namespace CH

theorem term_inj : ∀ {c c' : CH}, c.term = c'.term → c = c'
  | base h d, base h' d', e => by
    simp only [term, STerm.app.injEq] at e
    have h1 := tower_inj e.1.2
    have h2 := tower_inj e.2
    obtain rfl : h = h' := by omega
    obtain rfl : d = d' := by omega
    rfl
  | pre h b, pre h' b', e => by
    simp only [term, STerm.app.injEq] at e
    obtain rfl := tower_inj e.1.2
    rw [term_inj e.2]
  | base h d, pre h' b', e => by
    simp only [term, STerm.app.injEq] at e
    exact absurd e.2 (tower_ne_chain _ _)
  | pre h b, base h' d', e => by
    simp only [term, STerm.app.injEq] at e
    exact absurd e.2.symm (tower_ne_chain _ _)

def elig (p : CH) : Prop := p.dd ≤ 1 ∧ p.del = true

def V (p : CH) : STerm :=
  if p.inner0 then .app (base 0 p.dd).term p.term else .app p.vtop.term p.g.term

theorem g_elig {p : CH} (hp : p.elig) : p.g.elig := by
  refine ⟨hp.1, ?_⟩
  show (pre p.dd p).del = true
  rcases (show p.dd = 0 ∨ p.dd = 1 by have := hp.1; omega) with e | e
  · rw [e]; rfl
  · rw [e]; exact hp.2

theorem g_ne (p : CH) : p.g.term ≠ p.term := by
  intro h
  have h2 : sizeOf (STerm.app (.app .s (tower p.dd)) p.term) = sizeOf p.term := congrArg sizeOf h
  simp at h2

theorem V_head (p : CH) (hp : p.elig) :
    ∃ y, HEval p.V (.app (.app .s p.g.term) y) ∧ Pass p.g.V (DispLe p.g.term) y := by
  cases hi : p.inner0
  · obtain ⟨b', hb'⟩ := vtop_pre0 p hp.2 hi
    have e1 : p.V = .app (pre 0 b').term p.g.term := by
      unfold V; rw [hi, hb']; rfl
    have hi' : b'.inner0 = false := by
      have := vtop_inner0 p; rw [hb', hi] at this; exact this
    have hd' : b'.dd = p.dd := by
      have := vtop_dd p; rw [hb'] at this; exact this
    refine ⟨.app b'.term p.g.term, e1 ▸ CH.heval_pre 0 b' p.g.term, ?_⟩
    have e2 : b'.bend p.g.term = .app p.g.term p.g.g.term := by
      unfold bend; rw [hi', hd']; rfl
    have e3 : p.g.V = .app p.g.vtop.term p.g.g.term := by
      unfold V; rw [g_inner0, hi]; rfl
    have h2 := (two b' p.g).1
    rw [e2] at h2
    exact h2.comp (e3 ▸ quiet_dispLe _ (strip p.g p.g.g))
  · have e1 : p.V = .app (base 0 p.dd).term p.term := by
      unfold V; rw [hi]; rfl
    refine ⟨.app p.term p.g.term, e1 ▸ CH.heval_base 0 p.dd p.term, ?_⟩
    have e2 : p.bend p.g.term = p.g.V := by
      unfold bend V; rw [g_inner0, hi]; rfl
    have h2 := (two p p.g).1
    rw [e2] at h2
    exact h2

theorem V_pass (p : CH) (hp : p.elig) : Pass p.g.V (DispLe p.g.term) p.V := by
  obtain ⟨y, hV, hy⟩ := V_head p hp
  exact .bin hV (dispLe_self p.g) (.fin p.g.nrm.ft) hy

theorem V_core (p : CH) (hp : p.elig) :
    (∀ t x y, HEval t (.app (.app .s x) y) → DispLe p.term x → ¬ BT t p.V) ∧
    (∀ t x, HEval t (.app .s x) → ¬ BT t p.V) := by
  obtain ⟨y0, hV, -⟩ := V_head p hp
  refine ⟨fun t x y ht hd hb => ?_, fun t x ht hb => BT_un_bin hb ht hV⟩
  have h1 := (BT_bin' hb ht hV).1
  exact p.g_ne (hd _ p.g.chain h1)

end CH

theorem FT.bin_inv {t x y : STerm} (h : FT t) (ht : HEval t (.app (.app .s x) y)) : FT x ∧ FT y := by
  cases h with
  | hl h => exact absurd ⟨_, ht⟩ h
  | s h => cases HEval.deterministic ht h
  | un h _ => cases HEval.deterministic ht h
  | bin h h1 h2 => cases HEval.deterministic ht h; exact ⟨h1, h2⟩

theorem FT.un_inv {t x : STerm} (h : FT t) (ht : HEval t (.app .s x)) : FT x := by
  cases h with
  | hl h => exact absurd ⟨_, ht⟩ h
  | s h => cases HEval.deterministic ht h
  | un h h1 => cases HEval.deterministic ht h; exact h1
  | bin h _ _ => cases HEval.deterministic ht h

def InR (t : STerm) : Prop := ∃ p : CH, p.elig ∧ Pass p.V (DispLe p.term) t

theorem InR.conv {t t' : STerm} (hc : Conv t t') (h : InR t') : InR t := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, hp, .conv hc h⟩

theorem InR.child_bin {t x y : STerm} (h : InR t) (ht : HEval t (.app (.app .s x) y)) :
    (¬ FT x → InR x) ∧ (¬ FT y → InR y) := by
  obtain ⟨p, hp, h⟩ := h
  induction h generalizing x y with
  | fin hf =>
    obtain ⟨h1, h2⟩ := hf.bin_inv ht
    exact ⟨fun h => absurd h1 h, fun h => absurd h2 h⟩
  | tgt =>
    obtain ⟨y0, hV, hy⟩ := p.V_head hp
    cases HEval.deterministic ht hV
    exact ⟨fun h => absurd p.g.nrm.ft h, fun _ => ⟨p.g, CH.g_elig hp, hy⟩⟩
  | conv hc _ ih =>
    obtain ⟨x0, y0, h0, hx, hy⟩ := heval_conv_bin hc ht
    obtain ⟨ih1, ih2⟩ := ih h0
    exact ⟨fun hn => (ih1 fun hf => hn (hf.conv hx.symm)).conv hx,
      fun hn => (ih2 fun hf => hn (hf.conv hy.symm)).conv hy⟩
  | un h1 _ _ => cases HEval.deterministic ht h1
  | bin h1 _ px py _ _ =>
    cases HEval.deterministic ht h1
    exact ⟨fun _ => ⟨p, hp, px⟩, fun _ => ⟨p, hp, py⟩⟩

theorem InR.child_un {t x : STerm} (h : InR t) (ht : HEval t (.app .s x)) (hn : ¬ FT x) : InR x := by
  obtain ⟨p, hp, h⟩ := h
  induction h generalizing x with
  | fin hf => exact absurd (hf.un_inv ht) hn
  | tgt =>
    obtain ⟨y0, hV, -⟩ := p.V_head hp
    cases HEval.deterministic ht hV
  | conv hc _ ih =>
    obtain ⟨x0, h0, hx⟩ := heval_conv_un hc ht
    exact (ih h0 fun hf => hn (hf.conv hx.symm)).conv hx
  | un h1 px _ =>
    cases HEval.deterministic ht h1
    exact ⟨p, hp, px⟩
  | bin h1 _ _ _ _ _ => cases HEval.deterministic ht h1

theorem R_root {w : STerm} (hw : InR w) (hn : ¬ FT w) {x y : STerm}
    (hx : HEval w (.app (.app .s x) y)) (c : CH) (hb : BT x c.term) :
    c.elig ∧ Pass c.V (DispLe c.term) w := by
  obtain ⟨p, hp, h⟩ := hw
  induction h generalizing x y with
  | fin hf => exact absurd hf hn
  | tgt =>
    obtain ⟨y0, hV, -⟩ := p.V_head hp
    cases HEval.deterministic hx hV
    have e := CH.term_inj (Nrm.bt_eq p.g.nrm c.nrm hb)
    subst e
    exact ⟨CH.g_elig hp, p.V_pass hp⟩
  | conv hc _ ih =>
    obtain ⟨x0, y0, h0, hx0, -⟩ := heval_conv_bin hc hx
    obtain ⟨h1, h2⟩ := ih (fun hf => hn (hf.conv hc.symm)) h0 ((conv_BT hx0).symm.trans hb)
    exact ⟨h1, .conv hc h2⟩
  | un h1 _ _ => cases HEval.deterministic hx h1
  | bin h1 hd px py _ _ =>
    cases HEval.deterministic hx h1
    have e := CH.term_inj (hd _ c.chain hb)
    subst e
    exact ⟨hp, .bin h1 hd px py⟩

theorem R_main {u : STerm} (hu : InR u) : ∀ {w : STerm}, InR w → ¬ Gap u w := by
  obtain ⟨p, hp, h⟩ := hu
  induction h with
  | fin hf => exact fun _ hg => hf.not_gap hg
  | conv hc _ ih => exact fun hw hg => ih hw (hg.conv_left hc)
  | tgt =>
    intro w hw hg
    obtain ⟨y0, hV, -⟩ := p.V_head hp
    obtain ⟨x', y', hw', hb, -⟩ := BT_bin hg.1 hV
    obtain ⟨hge, hwp⟩ := R_root hw hg.not_ft' hw' p.g hb.symm
    have hc := p.g.V_core hge
    exact pass_core hc.1 hc.2 (p.V_pass hp) hwp hg
  | un ht _ ihx =>
    intro w hw hg
    obtain ⟨x', hw', -⟩ := BT_un hg.1 ht
    have hgx := gap_un hg ht hw'
    exact ihx (hw.child_un hw' hgx.not_ft') hgx
  | @bin t x y ht hd px py ihx ihy =>
    intro w hw hg
    obtain ⟨x', y', hw', hbx, -⟩ := BT_bin hg.1 ht
    by_cases hdisp : ∃ c : CH, BT x c.term
    · obtain ⟨c, hc⟩ := hdisp
      have e := CH.term_inj (hd _ c.chain hc)
      subst e
      obtain ⟨-, hwp⟩ := R_root hw hg.not_ft' hw' c (hbx.symm.trans hc)
      have hcore := c.V_core hp
      exact pass_core hcore.1 hcore.2 (.bin ht hd px py) hwp hg
    · rcases gap_bin hg ht hw' with h | h
      · exact ihx ((hw.child_bin hw').1 h.not_ft') h
      · exact ihy ((hw.child_bin hw').2 h.not_ft') h

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem zlab_eq (s : ℕ × ℕ) : zlab s = (zstep s).2 := by
  obtain ⟨_ | m, n⟩ := s <;> rfl

theorem zstep_snd_ge (s : ℕ × ℕ) : s.2 ≤ (zstep s).2 := by
  obtain ⟨_ | m, n⟩ := s <;> simp [zstep]

theorem stream_inj {a b : ℕ × ℕ} (h : ∀ k, (zstep^[k] a).2 = (zstep^[k] b).2) : a = b := by
  obtain ⟨r, s⟩ := a
  obtain ⟨r', s'⟩ := b
  have hs : s = s' := h 0
  subst hs
  have key : ∀ r r' : ℕ, r < r' → (∀ k, (zstep^[k] (r, s)).2 = (zstep^[k] (r', s)).2) → False := by
    intro r r' hlt h
    have h1 := h (r + 1)
    rw [Function.iterate_succ_apply', iter_pos r r s le_rfl, iter_pos (r + 1) r' s hlt] at h1
    simp [zstep] at h1
  rcases lt_trichotomy r r' with hlt | rfl | hlt
  · exact (key r r' hlt h).elim
  · rfl
  · exact (key r' r hlt fun k => (h k).symm).elim

def Hm : ℕ → CH
  | 0 => .base 1 1
  | m + 1 => .pre 1 (Hm m)

def HHs (s : ℕ × ℕ) : STerm := .app (Hm s.1).term (Hm s.2).term

theorem Hm_del : ∀ m, (Hm m).del = false
  | 0 => rfl
  | m + 1 => Hm_del m

theorem HHs_head (s : ℕ × ℕ) :
    HEval (HHs s) (.app (.app .s (HHs (zstep s))) (.app (Hm (zstep s).2).term (HHs (zstep s)))) := by
  obtain ⟨_ | m, n⟩ := s
  · exact CH.heval_base 1 1 (Hm n).term
  · exact CH.heval_pre 1 (Hm m) (Hm n).term

theorem HHs_dull (s : ℕ × ℕ) : ¬ Ready (HHs s) := (Hm s.1).dull (Hm s.2).wide

theorem HHs_wide (s : ℕ × ℕ) : ¬ IsTower (HHs s) := (Hm s.1).app_wide _

theorem R_ft (m : ℕ) {v : STerm} (hw : ¬ IsTower v) (hd : ¬ Ready v) : FT (.app (Hm m).term v) :=
  (one (Hm m) hw hd).2 (Hm_del m)

theorem Hm_head_left : ∀ (m : ℕ) {v : STerm}, ¬ IsTower v → ¬ Ready v →
    ∃ x y, HEval (.app (Hm m).term v) (.app (.app .s x) y) ∧
      (m = 0 → HL x) ∧ ∀ m', m = m' + 1 → x = .app (Hm m').term v
  | 0, v, hw, hd => by
    refine ⟨_, _, CH.heval_base 1 1 v, fun _ => hl_of_dull hd (wide_app hw), fun m' h => ?_⟩
    exact absurd h (by omega)
  | m + 1, v, _, _ => by
    refine ⟨_, _, CH.heval_pre 1 (Hm m) v, fun h => absurd h (by omega), fun m' h => ?_⟩
    obtain rfl : m = m' := by omega
    rfl

theorem R_disc : ∀ (m m' : ℕ) {v v' : STerm}, ¬ IsTower v → ¬ Ready v → ¬ IsTower v' →
    ¬ Ready v' → BT (.app (Hm m).term v) (.app (Hm m').term v') → m = m' := by
  intro m
  induction m with
  | zero =>
    intro m' v v' hw hd hw' hd' hb
    cases m' with
    | zero => rfl
    | succ m' =>
      obtain ⟨x, y, h1, h2, -⟩ := Hm_head_left 0 hw hd
      obtain ⟨x', y', h1', -, h3'⟩ := Hm_head_left (m' + 1) hw' hd'
      have hb' := (BT_bin' hb h1 h1').1
      rw [h3' m' rfl] at hb'
      obtain ⟨_, _, h⟩ := Hm_head_left m' hw' hd'
      exact absurd ⟨_, h.1⟩ (BT_none hb' (h2 rfl))
  | succ m ih =>
    intro m' v v' hw hd hw' hd' hb
    cases m' with
    | zero =>
      obtain ⟨x, y, h1, -, h3⟩ := Hm_head_left (m + 1) hw hd
      obtain ⟨x', y', h1', h2', -⟩ := Hm_head_left 0 hw' hd'
      have hb' := (BT_bin' hb h1 h1').1
      rw [h3 m rfl] at hb'
      obtain ⟨_, _, h⟩ := Hm_head_left m hw hd
      exact absurd ⟨_, h.1⟩ (BT_none hb'.symm (h2' rfl))
    | succ m' =>
      obtain ⟨x, y, h1, -, h3⟩ := Hm_head_left (m + 1) hw hd
      obtain ⟨x', y', h1', -, h3'⟩ := Hm_head_left (m' + 1) hw' hd'
      have hb' := (BT_bin' hb h1 h1').1
      rw [h3 m rfl, h3' m' rfl] at hb'
      rw [ih m' hw hd hw' hd' hb']

theorem HH_stream : ∀ (k : ℕ) {a b : ℕ × ℕ}, BT (HHs a) (HHs b) →
    (zstep^[k + 1] a).2 = (zstep^[k + 1] b).2
  | k, a, b, hb => by
    have h := BT_bin' hb (HHs_head a) (HHs_head b)
    cases k with
    | zero =>
      exact R_disc _ _ (HHs_wide _) (HHs_dull _) (HHs_wide _) (HHs_dull _) h.2
    | succ k =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact HH_stream k h.1

theorem conv_of_heads {a b V : STerm} (ha : HEval a V) (hb : HEval b V) : Conv a b :=
  (conv_of_reflTransGen ha.redStar).trans (conv_of_reflTransGen hb.redStar).symm

theorem HH_conv {a b : ℕ × ℕ} (hb : BT (HHs a) (HHs b)) : Conv (HHs a) (HHs b) := by
  have e : zstep a = zstep b := stream_inj fun k => by
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
    exact HH_stream k hb
  have h := HHs_head b
  rw [← e] at h
  exact conv_of_heads (HHs_head a) h

def PPs (s : ℕ × ℕ) : STerm := .app (Zs s) .s

def GS (a : ℕ) (w : STerm) : STerm := .app (.app (G a) .s) w

theorem GS_succ_head (a : ℕ) (w : STerm) : HEval (GS (a + 1) w) (.app (.app .s w) (GS a w)) :=
  .jump (.jump (heval_lit .s (G a)) (heval_lit .s (.app (G a) .s))) (heval_lit w (GS a w))

theorem PPs_inW (s : ℕ × ℕ) : InW (PPs s) := ⟨s, rfl⟩

theorem GS_zero_hl (s : ℕ × ℕ) : HL (GS 0 (PPs s)) := hl_G0S (PPs_inW s)

theorem PPs_jump (s : ℕ × ℕ) {V : STerm} :
    HEval (PPs s) V ↔ HEval (GS (zstep s).2 (PPs (zstep s))) V := by
  rw [PPs, jump_iff (heval_Zs s), zlab_eq]
  rfl

theorem PPs_conv (s : ℕ × ℕ) : Conv (PPs s) (GS (zstep s).2 (PPs (zstep s))) := by
  have c1 := conv_of_reflTransGen (heval_Zs s).redStar
  have c2 := (conv_appL (b := .s) c1).trans (Conv.step (Red.redex _ _ _))
  rw [zlab_eq] at c2
  exact c2

theorem PPs_head (s : ℕ × ℕ) (a : ℕ) (ha : (zstep s).2 = a + 1) :
    HEval (PPs s) (.app (.app .s (PPs (zstep s))) (GS a (PPs (zstep s)))) := by
  rw [PPs_jump, ha]
  exact GS_succ_head a _

theorem not_bt_PP {t : STerm} (h : FT t) : ∀ s : ℕ × ℕ, 1 ≤ s.2 → ¬ BT t (PPs s) := by
  induction h with
  | hl ht =>
    intro s hs hb
    obtain ⟨a, ha⟩ : ∃ a, (zstep s).2 = a + 1 := ⟨(zstep s).2 - 1, by
      have := zstep_snd_ge s; omega⟩
    exact BT_none hb ht ⟨_, PPs_head s a ha⟩
  | s ht =>
    intro s hs hb
    obtain ⟨a, ha⟩ : ∃ a, (zstep s).2 = a + 1 := ⟨(zstep s).2 - 1, by
      have := zstep_snd_ge s; omega⟩
    cases HEval.deterministic (BT_s hb ht) (PPs_head s a ha)
  | un ht _ _ =>
    intro s hs hb
    obtain ⟨a, ha⟩ : ∃ a, (zstep s).2 = a + 1 := ⟨(zstep s).2 - 1, by
      have := zstep_snd_ge s; omega⟩
    exact BT_un_bin hb ht (PPs_head s a ha)
  | bin ht _ _ ih1 _ =>
    intro s hs hb
    obtain ⟨a, ha⟩ : ∃ a, (zstep s).2 = a + 1 := ⟨(zstep s).2 - 1, by
      have := zstep_snd_ge s; omega⟩
    exact ih1 (zstep s) (by omega) (BT_bin' hb ht (PPs_head s a ha)).1

theorem PPs_not_ft {s : ℕ × ℕ} (hs : 1 ≤ s.2) : ¬ FT (PPs s) :=
  fun h => not_bt_PP h s hs (BT.refl _)

theorem GS_len : ∀ (a a' : ℕ) {s s' : ℕ × ℕ}, BT (GS a (PPs s)) (GS a' (PPs s')) → a = a'
  | 0, 0, _, _, _ => rfl
  | 0, a' + 1, _, _, hb => absurd ⟨_, GS_succ_head a' _⟩ (BT_none hb (GS_zero_hl _))
  | a + 1, 0, _, _, hb => absurd ⟨_, GS_succ_head a _⟩ (BT_none hb.symm (GS_zero_hl _))
  | a + 1, a' + 1, _, _, hb => by
    rw [GS_len a a' (BT_bin' hb (GS_succ_head a _) (GS_succ_head a' _)).2]

theorem PP_stream : ∀ (k : ℕ) {a b : ℕ × ℕ}, 1 ≤ a.2 → 1 ≤ b.2 → BT (PPs a) (PPs b) →
    (zstep^[k + 1] a).2 = (zstep^[k + 1] b).2
  | k, a, b, ha, hb', hb => by
    obtain ⟨i, hi⟩ : ∃ i, (zstep a).2 = i + 1 := ⟨(zstep a).2 - 1, by
      have := zstep_snd_ge a; omega⟩
    obtain ⟨j, hj⟩ : ∃ j, (zstep b).2 = j + 1 := ⟨(zstep b).2 - 1, by
      have := zstep_snd_ge b; omega⟩
    have h := BT_bin' hb (PPs_head a i hi) (PPs_head b j hj)
    cases k with
    | zero =>
      show (zstep a).2 = (zstep b).2
      rw [hi, hj, GS_len i j h.2]
    | succ k =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact PP_stream k (by omega) (by omega) h.1

theorem PP_conv {a b : ℕ × ℕ} (ha : 1 ≤ a.2) (hb' : 1 ≤ b.2) (hb : BT (PPs a) (PPs b)) :
    Conv (PPs a) (PPs b) := by
  have e : zstep a = zstep b := stream_inj fun k => by
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
    exact PP_stream k ha hb' hb
  have h := PPs_conv b
  rw [← e] at h
  exact (PPs_conv a).trans h.symm

def Hnode (t : STerm) : Prop := ∃ s, t = HHs s

def Pnode (t : STerm) : Prop := ∃ a s, t = GS (a + 1) (PPs s) ∧ 1 ≤ s.2

def InHP (t : STerm) : Prop := ∃ t', Conv t t' ∧ (Hnode t' ∨ Pnode t')

theorem InHP.conv {t t' : STerm} (hc : Conv t t') (h : InHP t') : InHP t := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, hc.trans hu, h⟩

theorem PPs_inHP {s : ℕ × ℕ} (hs : 1 ≤ s.2) : InHP (PPs s) := by
  obtain ⟨a, ha⟩ : ∃ a, (zstep s).2 = a + 1 := ⟨(zstep s).2 - 1, by
    have := zstep_snd_ge s; omega⟩
  refine ⟨_, PPs_conv s, Or.inr ⟨a, zstep s, by rw [ha], ?_⟩⟩
  have := zstep_snd_ge s; omega

theorem node_head {t : STerm} (h : Hnode t ∨ Pnode t) :
    ∃ x y, HEval t (.app (.app .s x) y) ∧ Quiet x ∧ (¬ FT x → InHP x) ∧ (¬ FT y → InHP y) := by
  rcases h with ⟨s, rfl⟩ | ⟨a, s, rfl, hs⟩
  · refine ⟨_, _, HHs_head s, quiet_of_dull (HHs_dull _), fun _ => ⟨_, .refl _, Or.inl ⟨_, rfl⟩⟩,
      fun hn => absurd (R_ft _ (HHs_wide _) (HHs_dull _)) hn⟩
  · refine ⟨_, _, GS_succ_head a _, fun c hc hb => PPs_not_ft hs ((hc.nrm.ft).bt hb.symm),
      fun _ => PPs_inHP hs, fun hn => ?_⟩
    cases a with
    | zero => exact absurd (FT.hl (GS_zero_hl s)) hn
    | succ a => exact ⟨_, .refl _, Or.inr ⟨a, s, rfl, hs⟩⟩

theorem InHP.head {t : STerm} (h : InHP t) :
    ∃ x y, HEval t (.app (.app .s x) y) ∧ Quiet x ∧ (¬ FT x → InHP x) ∧ (¬ FT y → InHP y) := by
  obtain ⟨u, hu, hn⟩ := h
  obtain ⟨x, y, h1, h2, h3, h4⟩ := node_head hn
  obtain ⟨x', y', h1', hx, hy⟩ := heval_conv_bin hu.symm h1
  refine ⟨x', y', h1', fun c hc hb => h2 c hc ((conv_BT hx).trans hb), fun hn => ?_, fun hn => ?_⟩
  · exact (h3 fun hf => hn (hf.conv hx)).conv hx.symm
  · exact (h4 fun hf => hn (hf.conv hy)).conv hy.symm

theorem InHP.not_un {t x : STerm} (h : InHP t) (ht : HEval t (.app .s x)) : False := by
  obtain ⟨_, _, h1, -⟩ := h.head
  cases HEval.deterministic ht h1

theorem node_pair {u w : STerm} (hu : Hnode u ∨ Pnode u) (hw : Hnode w ∨ Pnode w) (hb : BT u w) :
    Conv u w := by
  rcases hu with ⟨s, rfl⟩ | ⟨a, s, rfl, hs⟩ <;> rcases hw with ⟨s', rfl⟩ | ⟨a', s', rfl, hs'⟩
  · exact HH_conv hb
  · exfalso
    have h := (BT_bin' hb (HHs_head s) (GS_succ_head a' _)).2
    have hR := R_ft (zstep s).2 (HHs_wide (zstep s)) (HHs_dull (zstep s))
    obtain ⟨x, y, hx, -⟩ := Hm_head_left (zstep s).2 (HHs_wide (zstep s)) (HHs_dull (zstep s))
    cases a' with
    | zero => exact BT_none h.symm (GS_zero_hl s') ⟨_, hx⟩
    | succ a' =>
      have h2 := (BT_bin' h hx (GS_succ_head a' _)).1
      exact not_bt_PP (hR.bin_inv hx).1 s' hs' h2
  · exfalso
    have h := (BT_bin' hb (GS_succ_head a _) (HHs_head s')).2
    have hR := R_ft (zstep s').2 (HHs_wide (zstep s')) (HHs_dull (zstep s'))
    obtain ⟨x, y, hx, -⟩ := Hm_head_left (zstep s').2 (HHs_wide (zstep s')) (HHs_dull (zstep s'))
    cases a with
    | zero => exact BT_none h (GS_zero_hl s) ⟨_, hx⟩
    | succ a =>
      have h2 := (BT_bin' h (GS_succ_head a _) hx).1
      exact not_bt_PP (hR.bin_inv hx).1 s hs h2.symm
  · have ea := GS_len _ _ hb
    cases ea
    have h := (BT_bin' hb (GS_succ_head a _) (GS_succ_head a _)).1
    exact conv_app (Conv.refl _) (PP_conv hs hs' h)

theorem HP_main {u w : STerm} (hu : InHP u) (hw : InHP w) : ¬ Gap u w := by
  intro hg
  obtain ⟨u', hu', hnu⟩ := hu
  obtain ⟨w', hw', hnw⟩ := hw
  have hg' := (hg.conv_left hu').conv_right hw'
  exact hg'.2 (.conv (node_pair hnu hnw hg'.1))

theorem R_HP {u : STerm} (hu : InR u) : ∀ {w : STerm}, InHP w → ¬ Gap u w := by
  obtain ⟨p, hp, h⟩ := hu
  induction h with
  | fin hf => exact fun _ hg => hf.not_gap hg
  | conv hc _ ih => exact fun hw hg => ih hw (hg.conv_left hc)
  | tgt =>
    intro w hw hg
    obtain ⟨y0, hV, -⟩ := p.V_head hp
    obtain ⟨x, y, hw', hq, -⟩ := hw.head
    exact hq _ p.g.chain (BT_bin' hg.1 hV hw').1.symm
  | un ht _ _ =>
    intro w hw hg
    obtain ⟨x', hw', -⟩ := BT_un hg.1 ht
    exact hw.not_un hw'
  | bin ht _ _ _ ihx ihy =>
    intro w hw hg
    obtain ⟨x', y', hw', -, h3, h4⟩ := hw.head
    rcases gap_bin hg ht hw' with h | h
    · exact ihx (h3 h.not_ft') h
    · exact ihy (h4 h.not_ft') h

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def InU (t : STerm) : Prop := InR t ∨ InHP t

theorem U_main {u w : STerm} (hu : InU u) (hw : InU w) : ¬ Gap u w := by
  rcases hu with hu | hu <;> rcases hw with hw | hw
  · exact R_main hu hw
  · exact R_HP hu hw
  · exact fun hg => R_HP hw hu hg.symm
  · exact HP_main hu hw

theorem InU.child_bin {t x y : STerm} (h : InU t) (ht : HEval t (.app (.app .s x) y)) :
    (¬ FT x → InU x) ∧ (¬ FT y → InU y) := by
  rcases h with h | h
  · obtain ⟨h1, h2⟩ := h.child_bin ht
    exact ⟨fun hn => Or.inl (h1 hn), fun hn => Or.inl (h2 hn)⟩
  · obtain ⟨x', y', ht', -, h3, h4⟩ := h.head
    cases HEval.deterministic ht ht'
    exact ⟨fun hn => Or.inr (h3 hn), fun hn => Or.inr (h4 hn)⟩

theorem InU.child_un {t x : STerm} (h : InU t) (ht : HEval t (.app .s x)) (hn : ¬ FT x) : InU x := by
  rcases h with h | h
  · exact Or.inl (h.child_un ht hn)
  · exact (h.not_un ht).elim

inductive Cov : STerm → Prop
  | fin {t : STerm} : FT t → Cov t
  | u {t : STerm} : InU t → Cov t
  | conv {t t' : STerm} : Conv t t' → Cov t' → Cov t
  | un {t x : STerm} : HEval t (.app .s x) → Cov x → Cov t
  | bin {t x y : STerm} : HEval t (.app (.app .s x) y) → Cov x → Cov y → Cov t

theorem Cov.child_bin {t : STerm} (h : Cov t) : ∀ {x y : STerm}, HEval t (.app (.app .s x) y) →
    (¬ FT x → Cov x) ∧ (¬ FT y → Cov y) := by
  induction h with
  | fin hf =>
    intro x y ht
    obtain ⟨h1, h2⟩ := hf.bin_inv ht
    exact ⟨fun h => absurd h1 h, fun h => absurd h2 h⟩
  | u hu =>
    intro x y ht
    obtain ⟨h1, h2⟩ := hu.child_bin ht
    exact ⟨fun hn => .u (h1 hn), fun hn => .u (h2 hn)⟩
  | conv hc _ ih =>
    intro x y ht
    obtain ⟨x0, y0, h0, hx, hy⟩ := heval_conv_bin hc ht
    obtain ⟨ih1, ih2⟩ := ih h0
    exact ⟨fun hn => .conv hx (ih1 fun hf => hn (hf.conv hx.symm)),
      fun hn => .conv hy (ih2 fun hf => hn (hf.conv hy.symm))⟩
  | un h1 _ _ => intro x y ht; cases HEval.deterministic ht h1
  | bin h1 hx hy _ _ =>
    intro x y ht
    cases HEval.deterministic ht h1
    exact ⟨fun _ => hx, fun _ => hy⟩

theorem Cov.child_un {t : STerm} (h : Cov t) : ∀ {x : STerm}, HEval t (.app .s x) → ¬ FT x → Cov x := by
  induction h with
  | fin hf => intro x ht hn; exact absurd (hf.un_inv ht) hn
  | u hu => intro x ht hn; exact .u (hu.child_un ht hn)
  | conv hc _ ih =>
    intro x ht hn
    obtain ⟨x0, h0, hx⟩ := heval_conv_un hc ht
    exact .conv hx (ih h0 fun hf => hn (hf.conv hx.symm))
  | un h1 hx _ => intro x ht _; cases HEval.deterministic ht h1; exact hx
  | bin h1 _ _ _ _ => intro x ht; cases HEval.deterministic ht h1

theorem cov_gap1 {w : STerm} (hw : Cov w) : ∀ {u : STerm}, InU u → ¬ Gap u w := by
  induction hw with
  | fin h => exact fun _ hg => h.not_gap hg.symm
  | u h => exact fun hu => U_main hu h
  | conv hc _ ih => exact fun hu hg => ih hu (hg.conv_right hc)
  | un ht _ ih =>
    intro u hu hg
    obtain ⟨x0, hu', -⟩ := BT_un hg.1.symm ht
    have hgx := gap_un hg hu' ht
    exact ih (hu.child_un hu' hgx.not_ft) hgx
  | bin ht _ _ ihx ihy =>
    intro u hu hg
    obtain ⟨x0, y0, hu', -⟩ := BT_bin hg.1.symm ht
    rcases gap_bin hg hu' ht with h | h
    · exact ihx ((hu.child_bin hu').1 h.not_ft) h
    · exact ihy ((hu.child_bin hu').2 h.not_ft) h

theorem cov_gap {u : STerm} (hu : Cov u) : ∀ {w : STerm}, Cov w → ¬ Gap u w := by
  induction hu with
  | fin h => exact fun _ hg => h.not_gap hg
  | u h => exact fun hw => cov_gap1 hw h
  | conv hc _ ih => exact fun hw hg => ih hw (hg.conv_left hc)
  | un ht _ ih =>
    intro w hw hg
    obtain ⟨x', hw', -⟩ := BT_un hg.1 ht
    have hgx := gap_un hg ht hw'
    exact ih (hw.child_un hw' hgx.not_ft') hgx
  | bin ht _ _ ihx ihy =>
    intro w hw hg
    obtain ⟨x', y', hw', -⟩ := BT_bin hg.1 ht
    rcases gap_bin hg ht hw' with h | h
    · exact ihx ((hw.child_bin hw').1 h.not_ft') h
    · exact ihy ((hw.child_bin hw').2 h.not_ft') h

theorem Pass.cov {v : STerm} {D : STerm → Prop} {t : STerm} (h : Pass v D t) (hv : Cov v) : Cov t := by
  induction h with
  | fin h => exact .fin h
  | tgt => exact hv
  | conv hc _ ih => exact .conv hc ih
  | un h1 _ ih => exact .un h1 ih
  | bin h1 _ _ _ ih1 ih2 => exact .bin h1 ih1 ih2

theorem pass_next (p z : CH) :
    Pass (.app z.term (.app (tower (p.dd + 1)) z.term)) (fun _ => True) (.app p.term z.term) := by
  have h := (two p z).1.mono (D' := fun _ => True) (fun _ _ => trivial)
  cases hi : p.inner0
  · have e : p.bend z.term = .app z.term (.app (tower (p.dd + 1)) z.term) := by
      unfold CH.bend; rw [hi]; rfl
    rw [e] at h
    exact h
  · have e : p.bend z.term = .app (CH.base 0 p.dd).term z.term := by
      unfold CH.bend; rw [hi]; rfl
    rw [e] at h
    exact h.comp (.bin (CH.heval_base 0 p.dd z.term) trivial (.fin (CH.pre p.dd z).nrm.ft) .tgt)

theorem Hm_dd : ∀ m, (Hm m).dd = 1
  | 0 => rfl
  | m + 1 => Hm_dd m

theorem H_char : ∀ w : CH, w.dd = 1 → w.del = false → w.gate false = true → ∃ m, w = Hm m
  | .base h d, h1, h2, h3 => by
    simp only [CH.dd] at h1
    subst h1
    match h, h2, h3 with
    | 1, _, _ => exact ⟨0, rfl⟩
    | 0, h2, _ => simp [CH.del] at h2
    | 2, _, h3 => simp [CH.gate] at h3
    | h + 3, _, h3 => simp [CH.gate] at h3
  | .pre h b, h1, h2, h3 => by
    match h, h2, h3 with
    | 0, h2, _ => simp [CH.del] at h2
    | 1, h2, h3 =>
      obtain ⟨m, rfl⟩ := H_char b h1 h2 h3
      exact ⟨m + 1, rfl⟩
    | 2, _, h3 => simp [CH.gate] at h3
    | h + 3, _, h3 => simp [CH.gate] at h3

theorem InR_of_elig (w : CH) (hw : w.elig) : InR (.app w.term w.g.term) := by
  cases hi : w.inner0
  · refine ⟨w, hw, ?_⟩
    have e : w.V = .app w.vtop.term w.g.term := by unfold CH.V; rw [hi]; rfl
    rw [e]
    exact quiet_dispLe _ (strip w w.g)
  · refine ⟨w.g, CH.g_elig hw, ?_⟩
    have e : w.bend w.g.term = w.g.V := by
      unfold CH.bend CH.V; rw [CH.g_inner0, hi]; rfl
    have h := (two w w.g).1
    rw [e] at h
    exact h

theorem cov_X (w : CH) : Cov (.app w.term w.g.term) := by
  have hn : Pass (.app w.g.term w.g.g.term) (fun _ => True) (.app w.term w.g.term) := pass_next w w.g
  rcases (show w.dd = 0 ∨ w.dd = 1 ∨ 2 ≤ w.dd by omega) with hd | hd | hd
  · cases hdel : w.del
    · refine hn.cov (.u (Or.inl (InR_of_elig w.g ⟨?_, ?_⟩)))
      · show w.dd ≤ 1; omega
      · show (CH.pre w.dd w).del = true; rw [hd]; rfl
    · exact .u (Or.inl (InR_of_elig w ⟨by omega, hdel⟩))
  · cases hdel : w.del
    · cases hgt : w.gate false
      · have hg : w.gate w.g.del = false := by
          show w.gate (CH.pre w.dd w).del = false
          rw [hd]; show w.gate w.del = false; rw [hdel, hgt]
        exact .fin ((two w w.g).2 hg)
      · obtain ⟨m, rfl⟩ := H_char w hd hdel hgt
        refine .u (Or.inr ⟨_, .refl _, Or.inl ⟨(m, m + 1), ?_⟩⟩)
        show STerm.app (Hm m).term (CH.pre (Hm m).dd (Hm m)).term = .app (Hm m).term (Hm (m + 1)).term
        rw [Hm_dd]; rfl
    · exact .u (Or.inl (InR_of_elig w ⟨by omega, hdel⟩))
  · refine .fin (hn.ft ((two w.g w.g.g).2 ?_))
    obtain ⟨k, hk⟩ : ∃ k, w.dd = k + 2 := ⟨w.dd - 2, by omega⟩
    show (CH.pre w.dd w).gate (CH.pre (CH.pre w.dd w).dd (CH.pre w.dd w)).del = false
    have e : (CH.pre w.dd w).dd = w.dd := rfl
    rw [e, hk]
    cases k with
    | zero => simp [CH.gate, CH.del]
    | succ k => simp [CH.gate]

theorem cov_chp (p q : CH) : Cov (.app p.term q.term) := by
  have h1 := pass_next p q
  have h2 := pass_next q (CH.pre p.dd q)
  have h3 := cov_X (CH.pre p.dd q)
  exact h1.cov (h2.cov h3)

theorem cov_pres {t : STerm} (h : Pres t) : Cov t := by
  induction h with
  | hl h => exact .fin (.hl h)
  | s => exact .fin (.s .s)
  | un _ ih => exact .un (heval_Sb _) ih
  | bin _ _ ih1 ih2 => exact .bin (heval_lit _ _) ih1 ih2
  | chp hp hq =>
    obtain ⟨p, rfl⟩ := chain_CH hp
    obtain ⟨q, rfl⟩ := chain_CH hq
    exact cov_chp p q
  | zs m n =>
    have hc := PPs_conv (m, n)
    rcases hs : (zstep (m, n)).2 with _ | a
    · rw [hs] at hc
      exact .conv hc (.fin (.hl (GS_zero_hl _)))
    · rw [hs] at hc
      exact .u (Or.inr ⟨_, hc, Or.inr ⟨a, _, rfl, by omega⟩⟩)

theorem bt_pfin {a b : STerm} (h : BT a b) : Pfin a b := by
  obtain ⟨p, hp, hap⟩ := forestC a
  obtain ⟨q, hq, hbq⟩ := forestC b
  by_contra hn
  exact cov_gap (cov_pres hp) (cov_pres hq) ((Gap.conv_left hap ⟨h, hn⟩).conv_right hbq)

theorem bt_iff_pfin {a b : STerm} : BT a b ↔ Pfin a b := ⟨bt_pfin, Pfin.bt⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def memP (L : List (STerm × STerm)) (x y : STerm) : Bool := L.any fun q => q.1 == x && q.2 == y

theorem memP_iff {L : List (STerm × STerm)} {x y : STerm} : memP L x y = true ↔ (x, y) ∈ L := by
  simp only [memP, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩; exact hq
  · intro h; exact ⟨_, h, rfl, rfl⟩

def isUn (V : STerm) : Bool := !(V == .s) && (lft V == .s)

theorem isUn_iff {V : STerm} : isUn V = true ↔ ∃ x, V = .app .s x := by
  cases V with
  | s => simp [isUn]
  | app a b =>
    simp only [isUn, lft, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
    constructor
    · rintro ⟨-, rfl⟩; exact ⟨b, rfl⟩
    · rintro ⟨x, h⟩; cases h; exact ⟨by simp, rfl⟩

def shapeC (L : List (STerm × STerm)) (V W : STerm) : Bool :=
  (V == .s && W == .s) || (isUn V && isUn W && memP L (rgt V) (rgt W)) ||
  (isSxy V && isSxy W && memP L (rgt (lft V)) (rgt (lft W)) && memP L (rgt V) (rgt W))

def nodeOK (k : ℕ) (L : List (STerm × STerm)) (p : STerm × STerm) : Bool :=
  testC (Nat.pair (enc p.1) (enc p.2)) k ||
  (!((Hf k p.1).getD true) && !((Hf k p.2).getD true)) ||
  (((headF k p.1).bind fun V => (headF k p.2).map fun W => shapeC L V W).getD false)

def certOK (k : ℕ) (L : List (STerm × STerm)) : Bool := L.all (nodeOK k L)

theorem testC_conv {a b : STerm} {k : ℕ} (h : testC (Nat.pair (enc a) (enc b)) k = true) :
    Conv a b := by
  have := (testC_iff _).1 ⟨k, h⟩
  simpa [ConvCode, Nat.unpair_pair, dec_enc] using this

theorem hf_none {k : ℕ} {t : STerm} (h : ((Hf k t).getD true) = false) : HL t := by
  cases hk : Hf k t with
  | none => rw [hk] at h; cases h
  | some v =>
    rw [hk] at h
    cases h
    intro hh
    have := (Hf_sound k t false hk).2 hh
    cases this

theorem nodeOK_sound {k : ℕ} {L : List (STerm × STerm)} (n : ℕ) (IH : ∀ q ∈ L, BTn n q.1 q.2) {p : STerm × STerm} (hp : nodeOK k L p = true) :
    BTn (n + 1) p.1 p.2 := by
  simp only [nodeOK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hp
  rcases hp with (h | ⟨h1, h2⟩) | h
  · exact conv_BTn _ (testC_conv h)
  · exact Or.inl ⟨hf_none h1, hf_none h2⟩
  · cases ha : headF k p.1 with
    | none => rw [ha] at h; cases h
    | some V =>
      cases hb : headF k p.2 with
      | none => rw [ha, hb] at h; cases h
      | some W =>
        rw [ha, hb] at h
        have hV := headF_sound ha
        have hW := headF_sound hb
        simp only [Option.bind_some, Option.map_some, Option.getD_some, shapeC, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq] at h
        rcases h with (⟨rfl, rfl⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        · exact Or.inr (Or.inl ⟨hV, hW⟩)
        · obtain ⟨x, rfl⟩ := isUn_iff.1 h1
          obtain ⟨x', rfl⟩ := isUn_iff.1 h2
          exact Or.inr (Or.inr (Or.inl ⟨x, x', hV, hW, IH _ (memP_iff.1 h3)⟩))
        · obtain ⟨x, y, rfl⟩ := (isSxy_iff _).1 h1
          obtain ⟨x', y', rfl⟩ := (isSxy_iff _).1 h2
          exact Or.inr (Or.inr (Or.inr ⟨x, y, x', y', hV, hW, IH _ (memP_iff.1 h3),
            IH _ (memP_iff.1 h4)⟩))

theorem cert_sound {k : ℕ} {L : List (STerm × STerm)} (h : certOK k L = true) :
    ∀ p ∈ L, BT p.1 p.2 := by
  have hall : ∀ p ∈ L, nodeOK k L p = true := by
    simpa [certOK, List.all_eq_true] using h
  have key : ∀ n, ∀ p ∈ L, BTn n p.1 p.2 := by
    intro n
    induction n with
    | zero => exact fun _ _ => trivial
    | succ n ih => exact fun p hp => nodeOK_sound n ih (hall p hp)
  exact fun p hp n => key n p hp

theorem testC_mono {m k k' : ℕ} (h : testC m k = true) (hk : k ≤ k') : testC m k' = true := by
  simp only [testC, List.any_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨a, reach_mono hk ha, a, reach_mono hk hb, rfl⟩

def Good (L : List (STerm × STerm)) (N : ℕ) : Prop :=
  ∀ k, N ≤ k → ∀ L' : List (STerm × STerm), (∀ q ∈ L, q ∈ L') → ∀ p ∈ L, nodeOK k L' p = true

theorem good_leaf {a b : STerm} (h : Conv a b ∨ (HL a ∧ HL b)) : ∃ N, Good [(a, b)] N := by
  rcases h with h | ⟨ha, hb⟩
  · have : ConvCode (Nat.pair (enc a) (enc b)) := by
      simpa [ConvCode, Nat.unpair_pair, dec_enc] using h
    obtain ⟨k0, hk0⟩ := (testC_iff _).2 this
    refine ⟨k0, fun k hk L' _ p hp => ?_⟩
    rw [List.mem_singleton] at hp
    subst hp
    simp [nodeOK, testC_mono hk0 hk]
  · obtain ⟨Na, hNa⟩ := Hf_complete a
    obtain ⟨Nb, hNb⟩ := Hf_complete b
    refine ⟨max Na Nb, fun k hk L' _ p hp => ?_⟩
    rw [List.mem_singleton] at hp
    subst hp
    have e : ∀ {t : STerm} {N : ℕ}, (∀ n, N ≤ n → Hf n t ≠ none) → N ≤ k → HL t →
        (Hf k t).getD true = false := by
      intro t N hN hk' ht
      cases hk : Hf k t with
      | none => exact absurd hk (hN k hk')
      | some v =>
        cases v with
        | false => rfl
        | true => exact absurd ((Hf_sound k t true hk).1 rfl) ht
    simp [nodeOK, e hNa (le_of_max_le_left hk) ha, e hNb (le_of_max_le_right hk) hb]

theorem good_mono {L : List (STerm × STerm)} {N : ℕ} (h : Good L N) {L0 : List (STerm × STerm)}
    (hs : ∀ q ∈ L, q ∈ L0) {N0 : ℕ} (hN : N ≤ N0) :
    ∀ k, N0 ≤ k → ∀ L' : List (STerm × STerm), (∀ q ∈ L0, q ∈ L') → ∀ p ∈ L, nodeOK k L' p = true :=
  fun k hk L' hL' p hp => h k (hN.trans hk) L' (fun q hq => hL' q (hs q hq)) p hp

theorem pfd_good : ∀ (n : ℕ) {a b : STerm}, PfD n a b → ∃ L N, (a, b) ∈ L ∧ Good L N
  | 0, a, b, h => by
    obtain ⟨N, hN⟩ := good_leaf h
    exact ⟨_, N, List.mem_singleton_self _, hN⟩
  | n + 1, a, b, h => by
    rcases h with h | ⟨x, x', h1, h2, h3⟩ | ⟨x, y, x', y', h1, h2, h3, h4⟩
    · obtain ⟨N, hN⟩ := good_leaf h
      exact ⟨_, N, List.mem_singleton_self _, hN⟩
    · obtain ⟨L1, N1, hm1, hg1⟩ := pfd_good n h3
      obtain ⟨Na, hNa⟩ := headF_complete h1
      obtain ⟨Nb, hNb⟩ := headF_complete h2
      refine ⟨(a, b) :: L1, max N1 (max Na Nb), List.mem_cons_self, ?_⟩
      intro k hk L' hL' p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · have hx : (x, x') ∈ L' := hL' _ (List.mem_cons_of_mem _ hm1)
        simp only [nodeOK, hNa k (by omega), hNb k (by omega), Option.bind_some, Option.map_some,
          Option.getD_some, shapeC, Bool.or_eq_true]
        refine Or.inr (Or.inl (Or.inr ?_))
        simp [isUn, lft, rgt, memP_iff.2 hx]
      · exact good_mono hg1 (fun q hq => List.mem_cons_of_mem _ hq) (le_max_left _ _) k hk L' hL' p hp
    · obtain ⟨L1, N1, hm1, hg1⟩ := pfd_good n h3
      obtain ⟨L2, N2, hm2, hg2⟩ := pfd_good n h4
      obtain ⟨Na, hNa⟩ := headF_complete h1
      obtain ⟨Nb, hNb⟩ := headF_complete h2
      refine ⟨(a, b) :: (L1 ++ L2), max (max N1 N2) (max Na Nb), List.mem_cons_self, ?_⟩
      intro k hk L' hL' p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · have hx : (x, x') ∈ L' := hL' _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm1))
        have hy : (y, y') ∈ L' := hL' _ (List.mem_cons_of_mem _ (List.mem_append_right _ hm2))
        simp only [nodeOK, hNa k (by omega), hNb k (by omega), Option.bind_some, Option.map_some,
          Option.getD_some, shapeC, Bool.or_eq_true]
        refine Or.inr (Or.inr ?_)
        have e1 : isSxy (.app (.app .s x) y) = true := (isSxy_iff _).2 ⟨x, y, rfl⟩
        have e2 : isSxy (.app (.app .s x') y') = true := (isSxy_iff _).2 ⟨x', y', rfl⟩
        simp [e1, e2, lft, rgt, memP_iff.2 hx, memP_iff.2 hy]
      · rcases List.mem_append.1 hp with hp | hp
        · exact good_mono hg1 (fun q hq => List.mem_cons_of_mem _ (List.mem_append_left _ hq))
            (le_trans (le_max_left _ _) (le_max_left _ _)) k hk L' hL' p hp
        · exact good_mono hg2 (fun q hq => List.mem_cons_of_mem _ (List.mem_append_right _ hq))
            (le_trans (le_max_right _ _) (le_max_left _ _)) k hk L' hL' p hp

theorem cert_complete {a b : STerm} (h : BT a b) : ∃ L k, (a, b) ∈ L ∧ certOK k L = true := by
  obtain ⟨n, hn⟩ := bt_pfin h
  obtain ⟨L, N, hm, hg⟩ := pfd_good n hn
  refine ⟨L, N, hm, ?_⟩
  simp only [certOK, List.all_eq_true]
  exact fun p hp => hg N le_rfl L (fun _ h => h) p hp

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem memP_primrec :
    Primrec fun r : List (STerm × STerm) × (STerm × STerm) => memP r.1 r.2.1 r.2.2 :=
  Primrec.list_any Primrec.fst
    (Primrec.and.comp (Primrec.beq.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.beq.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂

theorem isUn_primrec : Primrec isUn :=
  Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp Primrec.id (Primrec.const _)))
    (Primrec.beq.comp lft_primrec (Primrec.const _))

theorem shapeC_primrec :
    Primrec fun r : List (STerm × STerm) × (STerm × STerm) => shapeC r.1 r.2.1 r.2.2 := by
  have hV : Primrec fun r : List (STerm × STerm) × (STerm × STerm) => r.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hW : Primrec fun r : List (STerm × STerm) × (STerm × STerm) => r.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hm : ∀ {f g : List (STerm × STerm) × (STerm × STerm) → STerm}, Primrec f → Primrec g →
      Primrec fun r => memP r.1 (f r) (g r) :=
    fun hf hg => memP_primrec.comp (Primrec.fst.pair (hf.pair hg))
  unfold shapeC
  refine Primrec.or.comp (Primrec.or.comp ?_ ?_) ?_
  · exact Primrec.and.comp (Primrec.beq.comp hV (Primrec.const _))
      (Primrec.beq.comp hW (Primrec.const _))
  · exact Primrec.and.comp (Primrec.and.comp (isUn_primrec.comp hV) (isUn_primrec.comp hW))
      (hm (rgt_primrec.comp hV) (rgt_primrec.comp hW))
  · exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (isSxy_primrec.comp hV)
      (isSxy_primrec.comp hW)) (hm (rgt_primrec.comp (lft_primrec.comp hV))
        (rgt_primrec.comp (lft_primrec.comp hW))))
      (hm (rgt_primrec.comp hV) (rgt_primrec.comp hW))

theorem nodeOK_primrec :
    Primrec fun r : (ℕ × List (STerm × STerm)) × (STerm × STerm) => nodeOK r.1.1 r.1.2 r.2 := by
  have hk : Primrec fun r : (ℕ × List (STerm × STerm)) × (STerm × STerm) => r.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hL : Primrec fun r : (ℕ × List (STerm × STerm)) × (STerm × STerm) => r.1.2 :=
    Primrec.snd.comp Primrec.fst
  have ha : Primrec fun r : (ℕ × List (STerm × STerm)) × (STerm × STerm) => r.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hb : Primrec fun r : (ℕ × List (STerm × STerm)) × (STerm × STerm) => r.2.2 :=
    Primrec.snd.comp Primrec.snd
  unfold nodeOK
  refine Primrec.or.comp (Primrec.or.comp ?_ ?_) ?_
  · exact testC_primrec.comp (Primrec₂.natPair.comp (enc_primrec.comp ha) (enc_primrec.comp hb)) hk
  · exact Primrec.and.comp
      (Primrec.not.comp (Primrec.option_getD.comp (Hf_primrec.comp hk ha) (Primrec.const true)))
      (Primrec.not.comp (Primrec.option_getD.comp (Hf_primrec.comp hk hb) (Primrec.const true)))
  · refine Primrec.option_getD.comp (Primrec.option_bind (headF_primrec.comp hk ha) ?_)
      (Primrec.const false)
    refine Primrec.option_map ((headF_primrec.comp hk hb).comp Primrec.fst) ?_
    exact (shapeC_primrec.comp ((hL.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂

theorem certOK_primrec : Primrec₂ certOK :=
  (Primrec.list_all Primrec.snd nodeOK_primrec.to₂).to₂

theorem re_of_search' {α β : Type} [Primcodable α] [Primcodable β] {P : α → Prop}
    (t : α → β → Bool) (ht : Computable₂ t) (h : ∀ a, (∃ b, t a b = true) ↔ P a) : REPred P := by
  let t' : α → ℕ → Bool := fun a n => ((Encodable.decode (α := β) n).map (t a)).getD false
  have ht' : Computable₂ t' :=
    (Computable.option_getD (Computable.option_map (Computable.decode.comp Computable.snd)
      (ht.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂) (Computable.const false)).to₂
  have hr : Partrec fun a => (Nat.rfind fun n => (t' a n : Part Bool)).map (fun _ => ()) :=
    (Partrec.rfind ht'.partrec₂).map (Computable.const ()).to₂
  have key : ∀ a, (∃ n, t' a n = true) ↔ P a := by
    intro a
    rw [← h]
    constructor
    · rintro ⟨n, hn⟩
      cases hd : Encodable.decode (α := β) n with
      | none => simp [t', hd] at hn
      | some b => exact ⟨b, by simpa [t', hd] using hn⟩
    · rintro ⟨b, hb⟩
      exact ⟨Encodable.encode b, by simp [t', Encodable.encodek, hb]⟩
  refine hr.of_eq fun a => ?_
  refine Part.ext' ?_ (fun _ _ => rfl)
  rw [← key]
  simp only [Part.map_Dom, Part.assert, Part.some_dom, exists_prop, and_true]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 h
    exact ⟨k, by simpa using Nat.rfind_spec hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨j, hj, _⟩ := Nat.rfind_min' (p := fun k => t' a k) hk
    exact Part.dom_iff_mem.2 ⟨j, hj⟩

theorem BT_re : REPred fun p : STerm × STerm => BT p.1 p.2 := by
  refine re_of_search' (β := List (STerm × STerm) × ℕ)
    (fun p c => memP c.1 p.1 p.2 && certOK c.2 c.1) ?_ ?_
  · exact (Primrec.and.comp (memP_primrec.comp ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.fst))))
      (certOK_primrec.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))).to_comp.to₂
  · intro p
    constructor
    · rintro ⟨⟨L, k⟩, h⟩
      simp only [Bool.and_eq_true] at h
      exact cert_sound h.2 p (memP_iff.1 h.1)
    · intro h
      obtain ⟨L, k, hm, hc⟩ := cert_complete h
      exact ⟨(L, k), by simp [memP_iff.2 hm, hc]⟩

theorem goal_of_C (hcore : ∀ a b, E a b → Conv a b) : Goal := goal_of_AC BT_re hcore

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem

def SufEq (x t : STerm) : Prop := x = t ∨ Above x t

theorem Above.trans {x y t : STerm} (h1 : Above x y) (h2 : Above y t) : Above x t := by
  induction h2 with
  | one f => exact .more f h1
  | more f _ ih => exact .more f ih

theorem SufEq.trans {x y t : STerm} (h1 : SufEq x y) (h2 : SufEq y t) : SufEq x t := by
  rcases h1 with rfl | h1
  · exact h2
  rcases h2 with rfl | h2
  · exact Or.inr h1
  · exact Or.inr (h1.trans h2)

theorem SufEq.app {x t : STerm} (f : STerm) (h : SufEq x t) : Above x (.app f t) := by
  rcases h with rfl | h
  · exact .one f
  · exact .more f h

theorem lift_red {y t : STerm} (h : Above y t) {c : STerm} (hc : RedStar y c) :
    ∃ t', RedStar t t' ∧ Above c t' := by
  induction h with
  | one f => exact ⟨_, hc.appR, .one f⟩
  | more f _ ih =>
    obtain ⟨t', h1, h2⟩ := ih
    exact ⟨_, h1.appR, .more f h2⟩

theorem lift_red' {y t : STerm} (h : SufEq y t) {c : STerm} (hc : RedStar y c) :
    ∃ t', RedStar t t' ∧ SufEq c t' := by
  rcases h with rfl | h
  · exact ⟨c, hc, Or.inl rfl⟩
  · obtain ⟨t', h1, h2⟩ := lift_red h hc; exact ⟨t', h1, Or.inr h2⟩

theorem down_red {x t : STerm} (h : Above x t) {t' : STerm} (r : Red t t') :
    ∃ x', RedStar x x' ∧ Above x' t' := by
  induction h generalizing t' with
  | one f =>
    cases r with
    | redex a b _ => exact ⟨x, .refl, .more _ (.one _)⟩
    | appL _ => exact ⟨x, .refl, .one _⟩
    | appR r => exact ⟨_, Relation.ReflTransGen.single r, .one _⟩
  | more f h ih =>
    cases r with
    | redex a b _ => exact ⟨x, .refl, .more _ (.more _ h)⟩
    | appL _ => exact ⟨x, .refl, .more _ h⟩
    | appR r =>
      obtain ⟨x', h1, h2⟩ := ih r
      exact ⟨x', h1, .more _ h2⟩

theorem down_red_star {x t t' : STerm} (h : Above x t) (r : RedStar t t') :
    ∃ x', RedStar x x' ∧ Above x' t' := by
  induction r with
  | refl => exact ⟨x, .refl, h⟩
  | tail _ r ih =>
    obtain ⟨x1, h1, h2⟩ := ih
    obtain ⟨x2, h3, h4⟩ := down_red h2 r
    exact ⟨x2, h1.trans h3, h4⟩

theorem down_red_star' {x t t' : STerm} (h : SufEq x t) (r : RedStar t t') :
    ∃ x', RedStar x x' ∧ SufEq x' t' := by
  rcases h with rfl | h
  · exact ⟨t', r, Or.inl rfl⟩
  · obtain ⟨x', h1, h2⟩ := down_red_star h r; exact ⟨x', h1, Or.inr h2⟩

def CLe (X T : STerm) : Prop := ∃ x t, Conv x X ∧ Conv t T ∧ SufEq x t

def CLt (X T : STerm) : Prop := ∃ x t, Conv x X ∧ Conv t T ∧ Above x t

theorem CLe.refl (X : STerm) : CLe X X := ⟨X, X, .refl _, .refl _, Or.inl rfl⟩

theorem CLt.le {X T : STerm} (h : CLt X T) : CLe X T :=
  let ⟨x, t, h1, h2, h3⟩ := h; ⟨x, t, h1, h2, Or.inr h3⟩

theorem clt_app (f X : STerm) : CLt X (.app f X) := ⟨X, _, .refl _, .refl _, .one f⟩

theorem Above.leaves_lt {x t : STerm} (h : Above x t) : leaves x < leaves t := by
  induction h with
  | one f => simp only [leaves]; have := leaves_pos f; omega
  | more f _ ih => simp only [leaves]; omega

theorem Above.irrefl (x : STerm) : ¬ Above x x := fun h => lt_irrefl _ h.leaves_lt

theorem comb {x y1 y2 t : STerm} (h1 : SufEq x y1) (hy : Conv y1 y2) (h2 : SufEq y2 t) :
    ∃ x' t', RedStar x x' ∧ RedStar t t' ∧ SufEq x' t' ∧
      ((Above x y1 ∨ Above y2 t) → Above x' t') := by
  obtain ⟨c, hc1, hc2⟩ := conv_iff_join.1 hy
  rcases h2 with rfl | h2
  · rcases h1 with rfl | h1
    · exact ⟨c, c, hc1, hc2, Or.inl rfl, fun h => by
        rcases h with h | h <;> exact absurd h (Above.irrefl _)⟩
    · obtain ⟨x', hx, ha⟩ := down_red_star h1 hc1
      exact ⟨x', c, hx, hc2, Or.inr ha, fun _ => ha⟩
  · obtain ⟨t', ht, hct⟩ := lift_red h2 hc2
    rcases h1 with rfl | h1
    · exact ⟨c, t', hc1, ht, Or.inr hct, fun _ => hct⟩
    · obtain ⟨x', hx, ha⟩ := down_red_star h1 hc1
      exact ⟨x', t', hx, ht, Or.inr (ha.trans hct), fun _ => ha.trans hct⟩

theorem CLe.trans {X Y T : STerm} (h1 : CLe X Y) (h2 : CLe Y T) : CLe X T := by
  obtain ⟨x, y1, hx, hy1, s1⟩ := h1
  obtain ⟨y2, t, hy2, ht, s2⟩ := h2
  obtain ⟨x', t', hxx, htt, s, -⟩ := comb s1 (.trans hy1 (.symm hy2)) s2
  exact ⟨x', t', .trans (.symm (conv_of_reflTransGen hxx)) hx,
    .trans (.symm (conv_of_reflTransGen htt)) ht, s⟩

theorem CLt.trans_le {X Y T : STerm} (h1 : CLt X Y) (h2 : CLe Y T) : CLt X T := by
  obtain ⟨x, y1, hx, hy1, s1⟩ := h1
  obtain ⟨y2, t, hy2, ht, s2⟩ := h2
  obtain ⟨x', t', hxx, htt, -, hs⟩ := comb (Or.inr s1) (.trans hy1 (.symm hy2)) s2
  exact ⟨x', t', .trans (.symm (conv_of_reflTransGen hxx)) hx,
    .trans (.symm (conv_of_reflTransGen htt)) ht, hs (Or.inl s1)⟩

theorem CLe.trans_lt {X Y T : STerm} (h1 : CLe X Y) (h2 : CLt Y T) : CLt X T := by
  obtain ⟨x, y1, hx, hy1, s1⟩ := h1
  obtain ⟨y2, t, hy2, ht, s2⟩ := h2
  obtain ⟨x', t', hxx, htt, -, hs⟩ := comb s1 (.trans hy1 (.symm hy2)) (Or.inr s2)
  exact ⟨x', t', .trans (.symm (conv_of_reflTransGen hxx)) hx,
    .trans (.symm (conv_of_reflTransGen htt)) ht, hs (Or.inr s2)⟩

theorem CLt.irrefl (X : STerm) : ¬ CLt X X := by
  rintro ⟨x, t, hx, ht, ha⟩
  exact not_conv_above ha (.trans hx (.symm ht))

theorem CLe.antisymm {X Y : STerm} (h1 : CLe X Y) (h2 : CLe Y X) : Conv X Y := by
  obtain ⟨x, y, hx, hy, s⟩ := h1
  rcases s with rfl | s
  · exact .trans (.symm hx) hy
  · exact absurd ((show CLt X Y from ⟨x, y, hx, hy, s⟩).trans_le h2) (CLt.irrefl X)

theorem CLe.conv_left {X X' T : STerm} (h : CLe X T) (hX : Conv X X') : CLe X' T :=
  let ⟨x, t, h1, h2, h3⟩ := h; ⟨x, t, .trans h1 hX, h2, h3⟩

theorem CLe.conv_right {X T T' : STerm} (h : CLe X T) (hT : Conv T T') : CLe X T' :=
  let ⟨x, t, h1, h2, h3⟩ := h; ⟨x, t, h1, .trans h2 hT, h3⟩

theorem sufEq_total {x y t : STerm} (hx : SufEq x t) (hy : SufEq y t) : SufEq x y ∨ SufEq y x := by
  rcases hx with rfl | hx
  · exact Or.inr hy
  rcases hy with rfl | hy
  · exact Or.inl (Or.inr hx)
  induction hx generalizing y with
  | one f =>
    cases hy with
    | one => exact Or.inl (Or.inl rfl)
    | more _ h => exact Or.inr (Or.inr h)
  | more f hx' ih =>
    cases hy with
    | one => exact Or.inl (Or.inr hx')
    | more _ h =>
      rename_i Y
      exact ih h

theorem CLe.total {X Y T : STerm} (h1 : CLe X T) (h2 : CLe Y T) : CLe X Y ∨ CLe Y X := by
  obtain ⟨x, t1, hx, ht1, s1⟩ := h1
  obtain ⟨y, t2, hy, ht2, s2⟩ := h2
  obtain ⟨c, hc1, hc2⟩ := conv_iff_join.1 (.trans ht1 (.symm ht2))
  obtain ⟨x', hxx, sx⟩ := down_red_star' s1 hc1
  obtain ⟨y', hyy, sy⟩ := down_red_star' s2 hc2
  have cx : Conv x' X := .trans (.symm (conv_of_reflTransGen hxx)) hx
  have cy : Conv y' Y := .trans (.symm (conv_of_reflTransGen hyy)) hy
  rcases sufEq_total sx sy with h | h
  · exact Or.inl ⟨x', y', cx, cy, h⟩
  · exact Or.inr ⟨y', x', cy, cx, h⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

theorem not_lev1_above {X t : STerm} (h : Above X t) : ¬ Lev 1 X t := by
  intro hc
  obtain ⟨e, M, hM⟩ := initB_above h
  have hrow : RowR (initB X) (initB t) none := by rw [hM]; exact row_prefix _ e M
  obtain ⟨ps, hps, -⟩ := (lev_succ_iff_row 0 hrow).1 hc
  cases hps

theorem E_of_conv {a b : STerm} (h : Conv a b) : E a b := E_adm.conv h

theorem E.trans' {a b c : STerm} (h1 : E a b) (h2 : E b c) : E a c := E_adm.trans h1 h2

theorem E.symm' {a b : STerm} (h : E a b) : E b a := E_adm.symm h

theorem E_chain {Y1 Y2 T : STerm} (h1 : CLe Y1 T) (h2 : CLe Y2 T) (h : E Y1 Y2) : Conv Y1 Y2 := by
  have key : ∀ {A B : STerm}, CLe A B → E A B → Conv A B := by
    intro A B hab he
    obtain ⟨x, y, hx, hy, hs⟩ := hab
    rcases hs with rfl | hab
    · exact hx.symm.trans hy
    · exfalso
      have : E x y := (E_of_conv hx).trans' (he.trans' (E_of_conv hy.symm))
      exact not_lev1_above hab (this 1)
  rcases CLe.total h1 h2 with h' | h'
  · exact key h' h
  · exact (key h' h.symm').symm

def topV (B : List Edge) : STerm := B.foldl (fun _ e => .app e.1 e.2) .s

theorem foldl_ignore (L : List Edge) (hL : L ≠ []) (x y : STerm) :
    L.foldl (fun _ e => STerm.app e.1 e.2) x = L.foldl (fun _ e => STerm.app e.1 e.2) y := by
  induction L generalizing x y with
  | nil => exact absurd rfl hL
  | cons e L _ => rfl

theorem topV_cons (e : Edge) (L : List Edge) :
    topV (e :: L) = if L = [] then .app e.1 e.2 else topV L := by
  by_cases h : L = []
  · subst h; rw [ite_t rfl]; rfl
  · rw [ite_f h]; exact foldl_ignore L h _ _

theorem topV_initB : ∀ t : STerm, topV (initB t) = t
  | .s => rfl
  | .app f z => by
    rw [initB_app]
    simp [topV, List.foldl_append]

theorem cut_of_mem : ∀ {B : List Edge}, CB B → ∀ e ∈ B, CLe (.app e.1 e.2) (topV B)
  | [], _, e, he => absurd he (by simp)
  | [e0], _, e, he => by
    rw [List.mem_singleton] at he
    subst he
    rw [topV_cons, ite_t rfl]
    exact CLe.refl _
  | e0 :: e1 :: L, hc, e, he => by
    have ih := cut_of_mem (B := e1 :: L) hc.2
    rw [topV_cons, ite_f (List.cons_ne_nil _ _)]
    rcases List.mem_cons.1 he with rfl | he
    · have h1 : CLe (.app e.1 e.2) e1.2 := (CLe.refl _).conv_right hc.1.symm
      exact h1.trans ((clt_app e1.1 e1.2).le.trans (ih e1 List.mem_cons_self))
    · exact ih e he

theorem base_of_mem {B : List Edge} (hc : CB B) {e : Edge} (he : e ∈ B) : CLe e.2 (topV B) :=
  (clt_app e.1 e.2).le.trans (cut_of_mem hc e he)

theorem initB_bot : ∀ t : STerm, initB t = [] ∨ ∃ f L, initB t = (f, .s) :: L
  | .s => Or.inl rfl
  | .app f z => by
    rw [initB_app]
    rcases initB_bot z with h | ⟨g, L, h⟩
    · have hz : z = .s := by
        cases z with
        | s => rfl
        | app a b => rw [initB_app] at h; simp at h
      subst hz
      rw [h]
      exact Or.inr ⟨f, [], rfl⟩
    · rw [h]
      exact Or.inr ⟨g, L ++ [(f, z)], rfl⟩

theorem botR_initB {R : STerm → STerm → Prop} (hr : ∀ a, R a a) (a b : STerm) :
    BotR R (initB a) (initB b) := by
  rcases initB_bot a with ha | ⟨f, L, ha⟩ <;> rcases initB_bot b with hb | ⟨g, M, hb⟩ <;>
    simp only [ha, hb, BotR]
  exact hr _

theorem above_base {y p : STerm} (h : Above y p) : ∃ f, (f, y) ∈ initB p := by
  induction h with
  | one f => exact ⟨f, by rw [initB_app]; simp⟩
  | @more f Y _ ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨g, by rw [initB_app]; exact List.mem_append_left _ hg⟩

structure Cong (R : STerm → STerm → Prop) : Prop where
  refl : ∀ a, R a a
  symm : ∀ {a b}, R a b → R b a
  trans : ∀ {a b c}, R a b → R b c → R a c
  app : ∀ {a b c d}, R a b → R c d → R (.app a c) (.app b d)
  conv : ∀ {a b}, Conv a b → R a b

theorem cong_E : Cong E := ⟨E_adm.refl, E_adm.symm, E_adm.trans, E_adm.app, E_adm.conv⟩

theorem cong_conv : Cong Conv := ⟨Conv.refl, Conv.symm, Conv.trans, conv_app, id⟩

theorem CB_splitL {f z x y : STerm} {L : List Edge} (hf : HEval f (.app (.app .s x) y))
    (h : CB ((f, z) :: L)) : CB ((y, z) :: (.app x z, .app y z) :: L) := by
  refine ⟨.refl _, ?_⟩
  cases L with
  | nil => trivial
  | cons e L =>
    refine ⟨h.1.trans ?_, h.2⟩
    exact (conv_appL (conv_of_reflTransGen hf.redStar)).trans (.step (.redex _ _ _))

theorem topV_split {f z x y : STerm} {L : List Edge} (hf : HEval f (.app (.app .s x) y)) :
    Conv (topV ((y, z) :: (.app x z, .app y z) :: L)) (topV ((f, z) :: L)) := by
  rw [topV_cons, ite_f (List.cons_ne_nil _ _), topV_cons, topV_cons]
  by_cases hL : L = []
  · rw [ite_t hL, ite_t hL]
    exact ((conv_appL (conv_of_reflTransGen hf.redStar)).trans (.step (.redex _ _ _))).symm
  · rw [ite_f hL, ite_f hL]
    exact .refl _

theorem rowR_nil_iff {L1 L2 : List Edge} {ps : List (STerm × STerm)} (h : RowR L1 L2 (some ps)) :
    (L1 = [] ↔ L2 = []) := by
  generalize hres : some ps = res at h
  cases h <;> simp_all

theorem botR_next {R : STerm → STerm → Prop} (hR : Cong R) {f z g w : STerm} {L1 L2 : List Edge}
    (c1 : CB ((f, z) :: L1)) (c2 : CB ((g, w) :: L2)) (hfg : R f g) (hzw : R z w) :
    BotR R L1 L2 := by
  cases L1 with
  | nil => trivial
  | cons e1 L1 =>
    cases L2 with
    | nil => trivial
    | cons e2 L2 =>
      exact hR.trans (hR.conv c1.1) (hR.trans (hR.app hfg hzw) (hR.conv c2.1.symm))

theorem row_bases {R : STerm → STerm → Prop} (hR : Cong R) {B1 B2 : List Edge}
    {ps : List (STerm × STerm)} (h : RowR B1 B2 (some ps)) (c1 : CB B1) (c2 : CB B2)
    (hb : BotR R B1 B2) (hps : ∀ p ∈ ps, R p.1 p.2) :
    R (topV B1) (topV B2) ∧ ∀ e ∈ B1, ∃ w, CLe w (topV B2) ∧ R e.2 w := by
  generalize hres : some ps = res at h
  induction h generalizing ps with
  | nil => exact ⟨hR.refl _, fun e he => absurd he (by simp)⟩
  | nilL => cases hres
  | nilR => cases hres
  | type _ => cases hres
  | bad _ _ _ => cases hres
  | @ok f z g w L1 L2 res _ _ _ hrow ih =>
    cases res with
    | none => cases hres
    | some ps' =>
      simp only [Option.map_some, Option.some.injEq] at hres
      subst hres
      have hfg : R f g := hps (f, g) List.mem_cons_self
      have hzw : R z w := hb
      have hbn := botR_next hR c1 c2 hfg hzw
      obtain ⟨ih1, ih2⟩ := ih (CB_tail c1) (CB_tail c2) hbn
        (fun p hp => hps p (List.mem_cons_of_mem _ hp)) rfl
      have hn := rowR_nil_iff hrow
      refine ⟨?_, fun e he => ?_⟩
      · rw [topV_cons, topV_cons]
        by_cases h1 : L1 = []
        · rw [ite_t h1, ite_t (hn.1 h1)]; exact hR.app hfg hzw
        · rw [ite_f h1, ite_f (fun h => h1 (hn.2 h))]; exact ih1
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨w, base_of_mem c2 List.mem_cons_self, hzw⟩
        · obtain ⟨w', h1, h2⟩ := ih2 e he
          have hL2 : L2 ≠ [] := fun h2' => by rw [hn.2 h2'] at he; simp at he
          rw [topV_cons, ite_f hL2]
          exact ⟨w', h1, h2⟩
  | @splitL f z g w x y L1 L2 res _ _ _ hf _ ih =>
    subst hres
    obtain ⟨ih1, ih2⟩ := ih (CB_splitL hf c1) c2 hb hps rfl
    refine ⟨hR.trans (hR.conv (topV_split hf).symm) ih1, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ih2 (y, z) List.mem_cons_self
    · exact ih2 e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
  | stuckL _ _ _ _ => cases hres
  | @splitR f z g w a b L1 L2 res _ _ _ hg _ ih =>
    subst hres
    obtain ⟨ih1, ih2⟩ := ih c1 (CB_splitL hg c2) hb hps rfl
    refine ⟨hR.trans ih1 (hR.conv (topV_split hg)), fun e he => ?_⟩
    obtain ⟨w', h1, h2⟩ := ih2 e he
    exact ⟨w', h1.conv_right (topV_split hg), h2⟩
  | stuckR _ _ _ _ => cases hres

theorem E_run {a b : STerm} (h : E a b) :
    ∃ ps, RowR (initB a) (initB b) (some ps) ∧ ∀ p ∈ ps, E p.1 p.2 := by
  obtain ⟨res, hrow⟩ := rowHalts a b
  have hall : ∀ n, AllR (Lev n) res := fun n => (lev_succ_iff_row n hrow).1 (h (n + 1))
  obtain ⟨ps, rfl, -⟩ := hall 0
  refine ⟨ps, hrow, fun p hp n => ?_⟩
  obtain ⟨qs, hq, hqs⟩ := hall n
  cases hq
  exact hqs p hp

theorem cut_transfer {P Q Y : STerm} (hE : E P Q) (hY : CLe Y P) : ∃ Y', CLe Y' Q ∧ E Y Y' := by
  obtain ⟨y, p, hy, hp, hs⟩ := hY
  rcases hs with rfl | hab
  · exact ⟨Q, CLe.refl _, (E_of_conv (hy.symm.trans hp)).trans' hE⟩
  · obtain ⟨f, hf⟩ := above_base hab
    obtain ⟨ps, hrow, hps⟩ := E_run ((E_of_conv hp).trans' hE)
    obtain ⟨-, h2⟩ := row_bases cong_E hrow (CB_initB p) (CB_initB Q) (botR_initB E_adm.refl p Q) hps
    obtain ⟨w, hw, hyw⟩ := h2 (f, y) hf
    rw [topV_initB] at hw
    exact ⟨w, hw, (E_of_conv hy.symm).trans' hyw⟩

theorem row_first {B1 B2 : List Edge} {ps : List (STerm × STerm)} (h : RowR B1 B2 (some ps))
    (c1 : CB B1) (c2 : CB B2) (hb : BotR Conv B1 B2) (hne : ¬ Conv (topV B1) (topV B2)) :
    ∃ f g z w, (f, g) ∈ ps ∧ ¬ Conv f g ∧ Conv z w ∧ BT f g ∧
      CLe (.app f z) (topV B1) ∧ CLe (.app g w) (topV B2) := by
  generalize hres : some ps = res at h
  induction h generalizing ps with
  | nil => exact absurd (.refl _) hne
  | nilL => cases hres
  | nilR => cases hres
  | type _ => cases hres
  | bad _ _ _ => cases hres
  | @ok f z g w L1 L2 res _ hfg _ hrow ih =>
    cases res with
    | none => cases hres
    | some ps' =>
      simp only [Option.map_some, Option.some.injEq] at hres
      subst hres
      have hzw : Conv z w := hb
      by_cases hc : Conv f g
      · have hn := rowR_nil_iff hrow
        by_cases h1 : L1 = []
        · exfalso
          apply hne
          rw [topV_cons, topV_cons, ite_t h1, ite_t (hn.1 h1)]
          exact conv_app hc hzw
        · have hL2 : L2 ≠ [] := fun h' => h1 (hn.2 h')
          have e1 : topV ((f, z) :: L1) = topV L1 := by rw [topV_cons, ite_f h1]
          have e2 : topV ((g, w) :: L2) = topV L2 := by rw [topV_cons, ite_f hL2]
          rw [e1, e2] at hne ⊢
          obtain ⟨f', g', z', w', hm, h2, h3, h4, h5, h6⟩ :=
            ih (CB_tail c1) (CB_tail c2) (botR_next cong_conv c1 c2 hc hzw) hne rfl
          exact ⟨f', g', z', w', List.mem_cons_of_mem _ hm, h2, h3, h4, h5, h6⟩
      · exact ⟨f, g, z, w, List.mem_cons_self, hc, hzw, hfg, cut_of_mem c1 _ List.mem_cons_self,
          cut_of_mem c2 _ List.mem_cons_self⟩
  | @splitL f z g w x y L1 L2 res _ _ _ hf _ ih =>
    subst hres
    have hne' : ¬ Conv (topV ((y, z) :: (.app x z, .app y z) :: L1)) (topV ((g, w) :: L2)) :=
      fun h' => hne ((topV_split hf).symm.trans h')
    obtain ⟨f', g', z', w', hm, h2, h3, h4, h5, h6⟩ := ih (CB_splitL hf c1) c2 hb hne' rfl
    exact ⟨f', g', z', w', hm, h2, h3, h4, h5.conv_right (topV_split hf), h6⟩
  | stuckL _ _ _ _ => cases hres
  | @splitR f z g w a b L1 L2 res _ _ _ hg _ ih =>
    subst hres
    have hne' : ¬ Conv (topV ((f, z) :: L1)) (topV ((b, w) :: (.app a w, .app b w) :: L2)) :=
      fun h' => hne (h'.trans (topV_split hg))
    obtain ⟨f', g', z', w', hm, h2, h3, h4, h5, h6⟩ := ih c1 (CB_splitL hg c2) hb hne' rfl
    exact ⟨f', g', z', w', hm, h2, h3, h4, h5, h6.conv_right (topV_split hg)⟩
  | stuckR _ _ _ _ => cases hres

theorem clash {P Q : STerm} (hE : E P Q) (hne : ¬ Conv P Q) :
    ∃ L L' W W', E L L' ∧ ¬ Conv L L' ∧ Conv W W' ∧ BT L L' ∧
      CLe (.app L W) P ∧ CLe (.app L' W') Q := by
  obtain ⟨ps, hrow, hps⟩ := E_run hE
  have hne' : ¬ Conv (topV (initB P)) (topV (initB Q)) := by rwa [topV_initB, topV_initB]
  obtain ⟨f, g, z, w, hm, h2, h3, h4, h5, h6⟩ :=
    row_first hrow (CB_initB P) (CB_initB Q) (botR_initB Conv.refl P Q) hne'
  rw [topV_initB] at h5 h6
  exact ⟨f, g, z, w, hps _ hm, h2, h3, h4, h5, h6⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem SufEq.leaves_le {x t : STerm} (h : SufEq x t) : leaves x ≤ leaves t := by
  rcases h with rfl | h
  · exact le_rfl
  · exact h.leaves_lt.le

theorem suffix_conv_eq {a b c : STerm} (ha : SufEq a c) (hb : SufEq b c) (h : Conv a b) : a = b := by
  rcases sufEq_total ha hb with (e | h') | (e | h')
  · exact e
  · exact absurd h (not_conv_above h')
  · exact e.symm
  · exact absurd h.symm (not_conv_above h')

theorem expose {T : STerm} : ∀ (Ys : List STerm), (∀ Y ∈ Ys, CLe Y T) →
    ∃ t, Conv t T ∧ ∀ Y ∈ Ys, ∃ y, Conv y Y ∧ SufEq y t
  | [], _ => ⟨T, .refl _, fun _ h => absurd h (by simp)⟩
  | Y :: Ys, h => by
    obtain ⟨t, ht, hall⟩ := expose Ys fun Y' hY' => h Y' (List.mem_cons_of_mem _ hY')
    obtain ⟨y0, t0, hy0, ht0, hs0⟩ := h Y List.mem_cons_self
    obtain ⟨c, h1, h2⟩ := conv_iff_join.1 (ht.trans ht0.symm)
    refine ⟨c, (conv_of_reflTransGen h1).symm.trans ht, fun Y' hY' => ?_⟩
    rcases List.mem_cons.1 hY' with rfl | hY'
    · obtain ⟨y', hy', hs'⟩ := down_red_star' hs0 h2
      exact ⟨y', (conv_of_reflTransGen hy').symm.trans hy0, hs'⟩
    · obtain ⟨y, hy, hs⟩ := hall Y' hY'
      obtain ⟨y', hy', hs'⟩ := down_red_star' hs h1
      exact ⟨y', (conv_of_reflTransGen hy').symm.trans hy, hs'⟩

def RayConv (f p : STerm) : Prop := ∃ k p0, RayN k f p0 ∧ Conv p0 p

theorem RayConv.refl (f : STerm) : RayConv f f := ⟨0, f, rfl, .refl _⟩

theorem RayConv.conv {f p p' : STerm} (h : RayConv f p) (hc : Conv p p') : RayConv f p' := by
  obtain ⟨k, p0, h1, h2⟩ := h
  exact ⟨k, p0, h1, h2.trans hc⟩

theorem RayConv.step {f a b : STerm} (h : RayConv f (.app (.app .s a) b)) : RayConv f b := by
  obtain ⟨k, p0, h1, h2⟩ := h
  obtain ⟨W, hW, hc⟩ := heval_conv h2.symm (heval_lit a b)
  rcases conv_headRel (Or.inr (Or.inr ⟨a, b, rfl⟩)) hW.isHead hc with ⟨e, -⟩ | ⟨_, _, e, -⟩ |
    ⟨a0, b0, a', b', e, rfl, -, hb⟩
  · cases e
  · cases e
  · cases e
    exact ⟨k + 1, b', h1.succ' ⟨a', hW⟩, hb.symm⟩

theorem red_bottom_step {f p z z' u : STerm} (hp : RayConv f p) (hz : RedStar z z')
    (r : Red (.app p z') u) : ∃ p' z'', SufEq (.app p' z'') u ∧ RedStar z z'' ∧ RayConv f p' := by
  cases r with
  | redex a b _ => exact ⟨b, z', Or.inr (.one _), hz, hp.step⟩
  | appL r => exact ⟨_, z', Or.inl rfl, hz, hp.conv (.step r)⟩
  | appR r => exact ⟨p, _, Or.inl rfl, hz.tail r, hp⟩

theorem down_red1 {x t : STerm} (h : Above x t) {t' : STerm} (r : Red t t') :
    Above x t' ∨ ∃ x', Red x x' ∧ Above x' t' := by
  induction h generalizing t' with
  | one f =>
    cases r with
    | redex a b _ => exact Or.inl (.more _ (.one _))
    | appL _ => exact Or.inl (.one _)
    | appR r => exact Or.inr ⟨_, r, .one _⟩
  | more f h ih =>
    cases r with
    | redex a b _ => exact Or.inl (.more _ (.more _ h))
    | appL _ => exact Or.inl (.more _ h)
    | appR r =>
      rcases ih r with h' | ⟨x', r', h'⟩
      · exact Or.inl (.more _ h')
      · exact Or.inr ⟨x', r', .more _ h'⟩

theorem red_bottom {f z c : STerm} (h : RedStar (.app f z) c) :
    ∃ p z', SufEq (.app p z') c ∧ RedStar z z' ∧ RayConv f p := by
  induction h with
  | refl => exact ⟨f, z, Or.inl rfl, .refl, .refl f⟩
  | @tail c c' _ r ih =>
    obtain ⟨p, z', hs, hz, hp⟩ := ih
    rcases hs with e | hab
    · rw [← e] at r
      exact red_bottom_step hp hz r
    · rcases down_red1 hab r with h' | ⟨x', r', h'⟩
      · exact ⟨p, z', Or.inr h', hz, hp⟩
      · obtain ⟨p', z'', hs', hz', hp'⟩ := red_bottom_step hp hz r'
        exact ⟨p', z'', hs'.trans (Or.inr h'), hz', hp'⟩

theorem track2 {z r t c : STerm} (hz : SufEq z r) (hr : SufEq r t) (h : RedStar t c) :
    ∃ z' r', RedStar z z' ∧ RedStar r r' ∧ SufEq z' r' ∧ SufEq r' c := by
  obtain ⟨r', h1, h2⟩ := down_red_star' hr h
  obtain ⟨z', h3, h4⟩ := down_red_star' hz h1
  exact ⟨z', r', h3, h1, h4, h2⟩

theorem succ_suffix {p z r c : STerm} (h1 : SufEq (.app p z) c) (h2 : SufEq r c) (h3 : Above z r) :
    SufEq (.app p z) r := by
  rcases sufEq_total h1 h2 with h | h
  · exact h
  · rcases h with e | h
    · exact Or.inl e.symm
    ·
      have : SufEq r z := by
        cases h with
        | one => exact Or.inl rfl
        | more _ h => exact Or.inr h
      exact absurd (lt_of_lt_of_le h3.leaves_lt this.leaves_le) (lt_irrefl _)

theorem fact1 {f z r : STerm} (hzr : CLt z r) (hr : CLe r (.app f z)) :
    ∃ k p, RayN k f p ∧ CLe (.app p z) r := by
  have hz : CLe z (.app f z) := hzr.le.trans hr
  obtain ⟨t, ht, hall⟩ := expose (T := .app f z) [z, r] (fun Y hY => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl
    · exact hz
    · exact hr)
  obtain ⟨z1, hz1, hs1⟩ := hall z (by simp)
  obtain ⟨r1, hr1, hs2⟩ := hall r (by simp)
  have hab : Above z1 r1 := by
    rcases sufEq_total hs1 hs2 with h | h
    · rcases h with e | h
      · subst e; exact absurd ⟨z1, z1, hr1, hz1, Or.inl rfl⟩ (fun h' => CLt.irrefl _ (hzr.trans_le h'))
      · exact h
    · exact absurd ⟨r1, z1, hr1, hz1, h⟩ (fun h' => CLt.irrefl _ (hzr.trans_le h'))
  obtain ⟨c, h1, h2⟩ := conv_iff_join.1 ht
  obtain ⟨z2, r2, hz2, hr2, hs3, hs4⟩ := track2 (Or.inr hab) hs2 h1
  obtain ⟨p, z', hs5, hz', ⟨k, p0, hk, hp0⟩⟩ := red_bottom h2
  have hzz : Conv z' z2 :=
    (conv_of_reflTransGen hz').symm.trans (hz1.symm.trans (conv_of_reflTransGen hz2))
  have e := suffix_conv_eq (SufEq.trans (Or.inr (.one p)) hs5) (hs3.trans hs4) hzz
  subst e
  have hab2 : Above z' r2 := by
    rcases hs3 with e | h
    · exfalso
      subst e
      have : Conv z r := (conv_of_reflTransGen hz').trans
        ((conv_of_reflTransGen hr2).symm.trans hr1)
      exact CLt.irrefl _ (hzr.trans_le ((CLe.refl r).conv_right this.symm))
    · exact h
  have hsucc := succ_suffix hs5 hs4 hab2
  refine ⟨k, p0, hk, ⟨_, _, ?_, (conv_of_reflTransGen hr2).symm.trans hr1, hsucc⟩⟩
  exact conv_app hp0.symm (conv_of_reflTransGen hz').symm

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem rayN_conv : ∀ (l : ℕ) {x x' y : STerm}, Conv x x' → RayN l x' y → ∃ y', RayN l x y' ∧ Conv y' y
  | 0, x, x', y, hc, h => by
    have e : x' = y := h
    subst e
    exact ⟨x, rfl, hc⟩
  | l + 1, x, x', y, hc, h => by
    obtain ⟨u, ⟨a, hu⟩, hr⟩ := h
    obtain ⟨a', u', hx, -, hu'⟩ := heval_conv_bin hc.symm hu
    obtain ⟨y', h1, h2⟩ := rayN_conv l hu'.symm hr
    exact ⟨y', ⟨u', ⟨a', hx⟩, h1⟩, h2⟩

theorem RayConv.trans {a p p' : STerm} (h1 : RayConv a p) (h2 : RayConv p p') : RayConv a p' := by
  obtain ⟨k, p0, hk, hp0⟩ := h1
  obtain ⟨l, p1, hl, hp1⟩ := h2
  obtain ⟨p2, h3, h4⟩ := rayN_conv l hp0 hl
  exact ⟨k + l, p2, hk.add h3, h4.trans hp1⟩

theorem app_suffix_unique {p q z c : STerm} (h1 : SufEq (.app p z) c) (h2 : SufEq (.app q z) c) :
    p = q := by
  have key : ∀ {p q : STerm}, Above (.app p z) (.app q z) → False := by
    intro p q h
    have : SufEq (.app p z) z := by
      cases h with
      | more _ h => exact Or.inr h
    have h1 := this.leaves_le
    simp only [leaves] at h1
    have := leaves_pos p
    omega
  rcases sufEq_total h1 h2 with (e | h) | (e | h)
  · injection e
  · exact (key h).elim
  · injection e with e; exact e.symm
  · exact (key h).elim

theorem replace_suffix {x t : STerm} (h : SufEq x t) {x' : STerm} (hc : Conv x x') :
    ∃ t', SufEq x' t' ∧ Conv t t' := by
  rcases h with rfl | h
  · exact ⟨x', Or.inl rfl, hc⟩
  · induction h with
    | one f => exact ⟨_, Or.inr (.one f), conv_appR hc⟩
    | more f _ ih =>
      obtain ⟨t', h1, h2⟩ := ih
      exact ⟨_, Or.inr (h1.app f), conv_appR h2⟩

theorem fact2_side {a z r0 z0 : STerm} (hzr : Above z0 r0) (hz0 : Conv z0 z)
    (hr : CLe r0 (.app a z)) :
    ∃ r1 z1 p, RedStar r0 r1 ∧ RedStar z0 z1 ∧ SufEq (.app p z1) r1 ∧ RayConv a p := by
  obtain ⟨ra, ta, hra, hta, hs⟩ := hr
  obtain ⟨ta', hs', hc'⟩ := replace_suffix hs hra
  obtain ⟨c, h1, h2⟩ := conv_iff_join.1 (hc'.symm.trans hta)
  obtain ⟨z1, r1, hz1, hr1, hs1, hs2⟩ := track2 (Or.inr hzr) hs' h1
  obtain ⟨p, z', hs3, hz', hp⟩ := red_bottom h2
  have hzz : Conv z' z1 :=
    (conv_of_reflTransGen hz').symm.trans (hz0.symm.trans (conv_of_reflTransGen hz1))
  have e := suffix_conv_eq (SufEq.trans (Or.inr (.one p)) hs3) (hs1.trans hs2) hzz
  subst e
  have hab : Above z' r1 := by
    rcases hs1 with e | h
    · exfalso
      subst e

      exact not_conv_above hzr ((conv_of_reflTransGen hz1).trans (conv_of_reflTransGen hr1).symm)
    · exact h
  exact ⟨r1, z', p, hr1, hz1, succ_suffix hs3 hs2 hab, hp⟩

theorem fact2 {a b z r : STerm} (hzr : CLt z r) (ha : CLe r (.app a z)) (hb : CLe r (.app b z)) :
    ∃ e, RayConv a e ∧ RayConv b e ∧ CLe (.app e z) r := by
  obtain ⟨z0, r0, hz0, hr0, hab⟩ := hzr
  have ha' : CLe r0 (.app a z) := (CLe.refl r).conv_left hr0.symm |>.trans ha
  have hb' : CLe r0 (.app b z) := (CLe.refl r).conv_left hr0.symm |>.trans hb
  obtain ⟨ra, za, p, hra, hza, hsa, hp⟩ := fact2_side hab hz0 ha'
  obtain ⟨rb, zb, q, hrb, hzb, hsb, hq⟩ := fact2_side hab hz0 hb'
  obtain ⟨c, h1, h2⟩ := conv_iff_join.1 ((conv_of_reflTransGen hra).symm.trans (conv_of_reflTransGen hrb))
  obtain ⟨u, hu1, hu2⟩ := down_red_star' hsa h1
  obtain ⟨v, hv1, hv2⟩ := down_red_star' hsb h2
  obtain ⟨p', z1, hs1, hz1, hp'⟩ := red_bottom hu1
  obtain ⟨q', z2, hs2, hz2, hq'⟩ := red_bottom hv1
  have hs1' := hs1.trans hu2
  have hs2' := hs2.trans hv2
  have hzz : Conv z1 z2 := (conv_of_reflTransGen hz1).symm.trans
    ((conv_of_reflTransGen hza).symm.trans ((conv_of_reflTransGen hzb).trans (conv_of_reflTransGen hz2)))
  have e := suffix_conv_eq (SufEq.trans (Or.inr (.one p')) hs1') (SufEq.trans (Or.inr (.one q')) hs2') hzz
  subst e
  have e2 := app_suffix_unique hs1' hs2'
  subst e2
  refine ⟨p', hp.trans hp', hq.trans hq', ⟨_, c, ?_, ?_, hs1'⟩⟩
  · exact conv_appR ((conv_of_reflTransGen hz1).symm.trans
      ((conv_of_reflTransGen hza).symm.trans hz0))
  · exact (conv_of_reflTransGen h1).symm.trans ((conv_of_reflTransGen hra).symm.trans hr0)

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem CLt_of_CLe_not_conv {X T : STerm} (h : CLe X T) (hn : ¬ Conv X T) : CLt X T := by
  obtain ⟨x, t, hx, ht, hs⟩ := h
  rcases hs with rfl | hs
  · exact absurd (hx.symm.trans ht) hn
  · exact ⟨x, t, hx, ht, hs⟩

theorem imm_succ {f x y r : STerm} (hf : HEval f (.app (.app .s x) y)) (hyr : CLt y r)
    (hr : CLe r f) : Conv r f := by
  obtain ⟨r0, t, hr0, ht, hs⟩ := hr
  have hfc := conv_of_reflTransGen hf.redStar
  obtain ⟨c, h1, h2⟩ := conv_iff_join.1 (ht.trans hfc)
  obtain ⟨r1, hr1, hs1⟩ := down_red_star' hs h1
  obtain ⟨x', y', rfl, -, hy'⟩ := redStar_Sxy_inv h2
  rcases hs1 with e | hab
  · subst e
    exact hr0.symm.trans ((conv_of_reflTransGen hr1).trans
      ((conv_of_reflTransGen h2).symm.trans hfc.symm))
  · exfalso
    have : SufEq r1 y' := by
      cases hab with
      | one => exact Or.inl rfl
      | more _ h => exact Or.inr h
    have hle : CLe r y := ⟨r1, y', (conv_of_reflTransGen hr1).symm.trans hr0,
      (conv_of_reflTransGen hy').symm, this⟩
    exact CLt.irrefl _ (hyr.trans_le hle)

theorem rayStep_le {f y : STerm} (h : RayStep y f) : CLt y f := by
  obtain ⟨x, hx⟩ := h
  exact (clt_app (.app .s x) y).trans_le ((CLe.refl _).conv_right (conv_of_reflTransGen hx.redStar).symm)

theorem ray_visits : ∀ (k : ℕ) {f p r : STerm}, RayN k f p → CLe p r → CLe r f →
    ∃ j u, j ≤ k ∧ RayN j f u ∧ Conv u r
  | 0, f, p, r, h, h1, h2 => by
    have e : f = p := h
    subst e
    exact ⟨0, f, le_rfl, rfl, (CLe.antisymm h2 h1).symm⟩
  | k + 1, f, p, r, h, h1, h2 => by
    obtain ⟨u, hu, hk⟩ := h
    have hlt : CLt u f := rayStep_le hu
    rcases CLe.total h2 hlt.le with h3 | h3
    · obtain ⟨j, v, hj, hv, hc⟩ := ray_visits k hk h1 h3
      exact ⟨j + 1, v, by omega, ⟨u, hu, hv⟩, hc⟩
    · by_cases hc : Conv u r
      · exact ⟨1, u, by omega, ⟨u, hu, rfl⟩, hc⟩
      · obtain ⟨x, hx⟩ := hu
        exact ⟨0, f, Nat.zero_le _, rfl, (imm_succ hx (CLt_of_CLe_not_conv h3 hc) h2).symm⟩

theorem ray_step_lt {f g : STerm} (h : RayStep g f) (z : STerm) : CLt (.app g z) (.app f z) := by
  obtain ⟨x, hx⟩ := h
  have : Conv (.app f z) (.app (.app x z) (.app g z)) :=
    (conv_appL (conv_of_reflTransGen hx.redStar)).trans (.step (.redex _ _ _))
  exact (clt_app (.app x z) (.app g z)).trans_le ((CLe.refl _).conv_right this.symm)

theorem rayN_le : ∀ (k : ℕ) {f p : STerm}, RayN k f p → CLe p f
  | 0, f, p, h => by
    have e : f = p := h
    subst e
    exact CLe.refl _
  | k + 1, _, _, h => by
    obtain ⟨u, hu, hk⟩ := h
    exact (rayN_le k hk).trans (rayStep_le hu).le

theorem RayConv.le {f p : STerm} (h : RayConv f p) : CLe p f := by
  obtain ⟨k, p0, hk, hc⟩ := h
  exact (rayN_le k hk).conv_left hc

theorem ray_of_le {a b e : STerm} (hab : CLe a b) (ha : RayConv a e) (hb : RayConv b e) :
    RayConv b a := by
  obtain ⟨k, p0, hk, hc⟩ := hb
  obtain ⟨j, u, -, hu, hu'⟩ := ray_visits k hk ((ha.le).conv_left hc.symm) hab
  exact ⟨j, u, hu, hu'⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem transfer_mono {Q Y1 Y2 Y1' Y2' : STerm} (h12 : CLe Y1 Y2) (e1 : E Y1 Y1') (e2 : E Y2 Y2')
    (h1' : CLe Y1' Q) (h2' : CLe Y2' Q) : CLe Y1' Y2' := by
  obtain ⟨Y1'', h3, h4⟩ := cut_transfer e2 h12
  have hc := E_chain (h3.trans h2') h1' (h4.symm'.trans' e1)
  exact h3.conv_left hc

theorem row_append : ∀ (L : List Edge) {M M' : List Edge} {res : Option (List (STerm × STerm))},
    RowR (L ++ M) (L ++ M') res →
      ∃ res', RowR M M' res' ∧ res = res'.map (fun r => L.map (fun e => (e.1, e.1)) ++ r)
  | [], M, M', res, h => ⟨res, h, by cases res <;> simp⟩
  | (f, w) :: L, M, M', res, h => by
    cases h with
    | type h => exact absurd Iff.rfl h
    | bad _ _ h => exact absurd (BT.refl _) h
    | @ok _ _ _ _ _ _ res0 _ _ _ hrow =>
      obtain ⟨res', h1, h2⟩ := row_append L hrow
      refine ⟨res', h1, ?_⟩
      subst h2
      cases res' <;> simp
    | splitL _ h => exact absurd (BT.refl _) h
    | stuckL _ h => exact absurd (BT.refl _) h
    | splitR _ h => exact absurd (BT.refl _) h
    | stuckR _ h => exact absurd (BT.refl _) h

theorem RayConv.of_heval {f x y : STerm} (h : HEval f (.app (.app .s x) y)) : RayConv f y :=
  ⟨1, y, ⟨y, ⟨x, h⟩, rfl⟩, .refl _⟩

theorem row_first_pair {B1 B2 : List Edge} {res : Option (List (STerm × STerm))} (h : RowR B1 B2 res) :
    ∀ {ps p z L1 q w L2}, res = some ps → B1 = (p, z) :: L1 → B2 = (q, w) :: L2 →
      ∃ p' q', RayConv p p' ∧ RayConv q q' ∧ (p', q') ∈ ps := by
  induction h with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | nilL => intro _ _ _ _ _ _ _ _ h; cases h
  | nilR => intro _ _ _ _ _ _ _ _ _ h; cases h
  | type _ => intro _ _ _ _ _ _ _ h; cases h
  | bad _ _ _ => intro _ _ _ _ _ _ _ h; cases h
  | @ok f z g w L1 L2 res _ _ _ _ _ =>
    intro ps p z' L1' q w' L2' hres h1 h2
    cases h1; cases h2
    cases res with
    | none => cases hres
    | some ps' =>
      simp only [Option.map_some, Option.some.injEq] at hres
      subst hres
      exact ⟨_, _, .refl _, .refl _, List.mem_cons_self⟩
  | @splitL f z g w x y L1 L2 res _ _ _ hf _ ih =>
    intro ps p z' L1' q w' L2' hres h1 h2
    cases h1; cases h2
    obtain ⟨p', q', h3, h4, h5⟩ := ih hres rfl rfl
    exact ⟨p', q', (RayConv.of_heval hf).trans h3, h4, h5⟩
  | stuckL _ _ _ _ => intro _ _ _ _ _ _ _ h; cases h
  | @splitR f z g w a b L1 L2 res _ _ _ hg _ ih =>
    intro ps p z' L1' q w' L2' hres h1 h2
    cases h1; cases h2
    obtain ⟨p', q', h3, h4, h5⟩ := ih hres rfl rfl
    exact ⟨p', q', h3, (RayConv.of_heval hg).trans h4, h5⟩
  | stuckR _ _ _ _ => intro _ _ _ _ _ _ _ h; cases h

theorem initB_suffix {p z t : STerm} (h : SufEq (.app p z) t) :
    ∃ M, initB t = initB z ++ (p, z) :: M := by
  rcases h with rfl | h
  · exact ⟨[], initB_app p z⟩
  · induction h with
    | one f => exact ⟨[(f, .app p z)], by rw [initB_app, initB_app]; simp⟩
    | @more f Y _ ih =>
      obtain ⟨M, hM⟩ := ih
      exact ⟨M ++ [(f, Y)], by rw [initB_app, hM]; simp⟩

theorem rayN_app_le : ∀ (k : ℕ) {b a : STerm}, RayN k b a → ∀ z, CLe (.app a z) (.app b z)
  | 0, b, a, h, z => by
    have e : b = a := h
    subst e
    exact CLe.refl _
  | k + 1, _, _, h, z => by
    obtain ⟨u, hu, hk⟩ := h
    exact (rayN_app_le k hk z).trans (ray_step_lt hu z).le

theorem remark {a b z P Q Q' : STerm} (h1 : CLt z P) (h2 : CLe P (.app a z)) (h3 : CLt z Q')
    (h4 : CLe Q' Q) (h5 : CLe Q' (.app b z)) (hE : E P Q) (hab : CLe a b) :
    CLe (.app a z) (.app b z) := by

  obtain ⟨z0, P0, hz0, hP0, hzP⟩ := h1
  have h2' : CLe P0 (.app a z0) :=
    ((CLe.refl P).conv_left hP0.symm).trans (h2.conv_right (conv_appR hz0.symm))
  obtain ⟨r1, z1, p, hr1, hz1, hs1, hp⟩ := fact2_side hzP (.refl _) h2'

  obtain ⟨z0', Q0, hz0', hQ0, hzQ⟩ := h3
  have h5' : CLe Q0 (.app b z0') :=
    ((CLe.refl Q').conv_left hQ0.symm).trans (h5.conv_right (conv_appR hz0'.symm))
  obtain ⟨s1, z2, q, hs1', hz2, hs2, hq⟩ := fact2_side hzQ (.refl _) h5'

  obtain ⟨Q1, tQ, hQ1, htQ, hsQ⟩ := h4
  have hQs : Conv Q1 s1 := hQ1.trans (hQ0.symm.trans (conv_of_reflTransGen hs1'))
  obtain ⟨tQ', hsQ', htQ'⟩ := replace_suffix hsQ hQs
  have hzz : Conv z2 z1 := (conv_of_reflTransGen hz2).symm.trans
    (hz0'.trans (hz0.symm.trans (conv_of_reflTransGen hz1)))
  obtain ⟨tQ'', hsQ'', htQ''⟩ := replace_suffix (hs2.trans hsQ') (conv_appR (a := q) hzz)

  have hEr : E r1 tQ'' := (E_of_conv ((conv_of_reflTransGen hr1).symm.trans hP0)).trans'
    (hE.trans' (E_of_conv (htQ.symm.trans (htQ'.trans htQ''))))
  obtain ⟨ps, hrow, hps⟩ := E_run hEr
  obtain ⟨M1, hM1⟩ := initB_suffix hs1
  obtain ⟨M2, hM2⟩ := initB_suffix hsQ''
  rw [hM1, hM2] at hrow
  obtain ⟨res', hrow', hres⟩ := row_append (initB z1) hrow
  cases res' with
  | none => cases hres
  | some ps' =>
    simp only [Option.map_some, Option.some.injEq] at hres
    obtain ⟨p', q', hp', hq', hm⟩ := row_first_pair hrow' rfl rfl rfl
    have hE' : E p' q' := hps _ (by rw [hres]; exact List.mem_append_right _ hm)
    have hpa : RayConv a p' := hp.trans hp'
    have hqb : RayConv b q' := hq.trans hq'
    have hc : Conv p' q' := E_chain (hpa.le.trans hab) hqb.le hE'
    have hba : RayConv b a := ray_of_le hab hpa (hqb.conv hc.symm)
    obtain ⟨k, a0, hk, ha0⟩ := hba
    exact ((rayN_app_le k hk z).conv_left (conv_appL ha0))

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def InCone (W P : STerm) : Prop :=
  CLe P W ∨ ∃ d c z, CLe d c ∧ CLe (.app c z) W ∧ CLe P (.app d z)

theorem cone_excl {W P Q d c z r : STerm} (hdc : CLe d c) (hcz : CLe (.app c z) W)
    (hP : CLe P (.app d z)) (hPW : ¬ CLe P W) (hzP : CLt z P) (hE : E P Q) (hzr : CLt z r)
    (hrQ : CLe r Q) (hrW : CLe r W) : False := by
  rcases CLe.total hrW hcz with h | h
  · exact hPW (hP.trans ((remark hzP hP hzr hrQ h hE hdc).trans hcz))
  · exact hPW (hP.trans ((remark hzP hP (clt_app c z) (h.trans hrQ) (CLe.refl _) hE hdc).trans hcz))

theorem below_of_cone {W P d c z : STerm} (hcz : CLe (.app c z) W) (hP : CLe P (.app d z))
    (hPW : ¬ CLe P W) : CLt z P := by
  have hzW : CLe z W := (clt_app c z).le.trans hcz
  rcases CLe.total (clt_app d z).le hP with h | h
  · by_cases hc : Conv z P
    · exact absurd (((CLe.refl z).conv_left hc).trans hzW) hPW
    · exact CLt_of_CLe_not_conv h hc
  · exact absurd (h.trans hzW) hPW

theorem cone1 {W P Q d c z : STerm} (hdc : CLe d c) (hcz : CLe (.app c z) W)
    (hP : CLe P (.app d z)) (hPW : ¬ CLe P W) (hQ : InCone W Q) (hE : E P Q) : Conv P Q := by
  have hzP := below_of_cone hcz hP hPW
  have hzW : CLe z W := (clt_app c z).le.trans hcz

  have caseW : CLe Q W → Conv P Q := by
    intro hQW
    rcases CLe.total hQW hzW with h | h
    · exact E_chain (CLe.refl P) (h.trans hzP.le) hE
    · by_cases hc : Conv z Q
      · exact E_chain (CLe.refl P) (((CLe.refl z).conv_left hc).trans hzP.le) hE
      · exact (cone_excl hdc hcz hP hPW hzP hE (CLt_of_CLe_not_conv h hc) (CLe.refl _) hQW).elim
  rcases hQ with hQW | ⟨a, b, w, hab, hbw, hQ⟩
  · exact caseW hQW
  by_cases hQW : CLe Q W
  · exact caseW hQW
  have hwQ := below_of_cone hbw hQ hQW
  have hwW : CLe w W := (clt_app b w).le.trans hbw

  have hzw : Conv z w := by
    rcases CLe.total hzW hwW with h | h
    · by_contra hc
      exact cone_excl hdc hcz hP hPW hzP hE (CLt_of_CLe_not_conv h hc) hwQ.le hwW
    · by_contra hc
      exact cone_excl hab hbw hQ hQW hwQ hE.symm' (CLt_of_CLe_not_conv h fun h' => hc h'.symm)
        hzP.le hzW
  have hbz : CLe (.app b z) W := hbw.conv_left (conv_appR hzw.symm)
  have hQz : CLe Q (.app a z) := hQ.conv_right (conv_appR hzw.symm)
  have hzQ : CLt z Q := by
    obtain ⟨x, t, hx, ht, hs⟩ := hwQ
    exact ⟨x, t, hx.trans hzw.symm, ht, hs⟩

  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, CLt z m ∧ CLe m (.app c z) ∧ CLe m (.app b z) := by
    rcases CLe.total hcz hbz with h | h
    · exact ⟨_, clt_app c z, CLe.refl _, h⟩
    · exact ⟨_, clt_app b z, h, CLe.refl _⟩
  obtain ⟨h, hch, hbh, -⟩ := fact2 hm1 hm2 hm3

  have hdh : CLe d h := by
    rcases CLe.total hch.le hdc with h1 | h1
    · obtain ⟨k, h0, hk, hh0⟩ := hch
      obtain ⟨j, u, -, hu, hud⟩ := ray_visits k hk (h1.conv_left hh0.symm) hdc
      exact absurd (hP.trans (((rayN_app_le j hu z).conv_left (conv_appL hud)).trans hcz)) hPW
    · exact h1
  have hah : CLe a h := by
    rcases CLe.total hbh.le hab with h1 | h1
    · obtain ⟨k, h0, hk, hh0⟩ := hbh
      obtain ⟨j, u, -, hu, hua⟩ := ray_visits k hk (h1.conv_left hh0.symm) hab
      exact absurd (hQz.trans (((rayN_app_le j hu z).conv_left (conv_appL hua)).trans hbz)) hQW
    · exact h1
  rcases CLe.total hdh hah with h1 | h1
  · have := remark hzP hP hzQ (CLe.refl Q) hQz hE h1
    exact E_chain (hP.trans this) hQz hE
  · have := remark hzQ hQz hzP (CLe.refl P) hP hE.symm' h1
    exact E_chain hP (hQz.trans this) hE

theorem cone {W P Q : STerm} (hP : InCone W P) (hQ : InCone W Q) (hE : E P Q) : Conv P Q := by
  by_cases hPW : CLe P W
  · by_cases hQW : CLe Q W
    · exact E_chain hPW hQW hE
    · rcases hQ with h | ⟨d, c, z, hdc, hcz, hQ⟩
      · exact absurd h hQW
      · exact (cone1 hdc hcz hQ hQW (Or.inl hPW) hE.symm').symm
  · rcases hP with h | ⟨d, c, z, hdc, hcz, hP⟩
    · exact absurd h hPW
    · exact cone1 hdc hcz hP hPW hQ hE

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem initB_above' {x t : STerm} (h : Above x t) : ∃ f M, initB t = initB x ++ (f, x) :: M := by
  induction h with
  | one f => exact ⟨f, [], initB_app f x⟩
  | @more f Y _ ih =>
    obtain ⟨g, M, hM⟩ := ih
    exact ⟨g, M ++ [(f, Y)], by rw [initB_app, hM]; simp⟩

theorem CB_append_right : ∀ (L : List Edge) {M : List Edge}, CB (L ++ M) → CB M
  | [], _, h => h
  | _ :: L, M, h => CB_append_right L (CB_tail (L := L ++ M) h)

theorem topV_append (L : List Edge) {M : List Edge} (hM : M ≠ []) : topV (L ++ M) = topV M := by
  unfold topV
  rw [List.foldl_append]
  exact foldl_ignore M hM _ _

theorem row_first' {X : STerm} {B1 B2 : List Edge} {ps : List (STerm × STerm)}
    (h : RowR B1 B2 (some ps)) (c1 : CB B1) (c2 : CB B2) (hb : BotR Conv B1 B2)
    (hX : ∀ e ∈ B1, CLe X e.2) (hne : ¬ Conv (topV B1) (topV B2)) :
    ∃ f g z w, (f, g) ∈ ps ∧ ¬ Conv f g ∧ Conv z w ∧ BT f g ∧
      CLe (.app f z) (topV B1) ∧ CLe (.app g w) (topV B2) ∧ CLe X z := by
  generalize hres : some ps = res at h
  induction h generalizing ps with
  | nil => exact absurd (.refl _) hne
  | nilL => cases hres
  | nilR => cases hres
  | type _ => cases hres
  | bad _ _ _ => cases hres
  | @ok f z g w L1 L2 res _ hfg _ hrow ih =>
    cases res with
    | none => cases hres
    | some ps' =>
      simp only [Option.map_some, Option.some.injEq] at hres
      subst hres
      have hzw : Conv z w := hb
      by_cases hc : Conv f g
      · have hn := rowR_nil_iff hrow
        by_cases h1 : L1 = []
        · exfalso
          apply hne
          rw [topV_cons, topV_cons, ite_t h1, ite_t (hn.1 h1)]
          exact conv_app hc hzw
        · have hL2 : L2 ≠ [] := fun h' => h1 (hn.2 h')
          have e1 : topV ((f, z) :: L1) = topV L1 := by rw [topV_cons, ite_f h1]
          have e2 : topV ((g, w) :: L2) = topV L2 := by rw [topV_cons, ite_f hL2]
          rw [e1, e2] at hne ⊢
          obtain ⟨f', g', z', w', hm, h2, h3, h4, h5, h6, h7⟩ :=
            ih (CB_tail c1) (CB_tail c2) (botR_next cong_conv c1 c2 hc hzw)
              (fun e he => hX e (List.mem_cons_of_mem _ he)) hne rfl
          exact ⟨f', g', z', w', List.mem_cons_of_mem _ hm, h2, h3, h4, h5, h6, h7⟩
      · exact ⟨f, g, z, w, List.mem_cons_self, hc, hzw, hfg, cut_of_mem c1 _ List.mem_cons_self,
          cut_of_mem c2 _ List.mem_cons_self, hX _ List.mem_cons_self⟩
  | @splitL f z g w x y L1 L2 res _ _ _ hf _ ih =>
    subst hres
    have hne' : ¬ Conv (topV ((y, z) :: (.app x z, .app y z) :: L1)) (topV ((g, w) :: L2)) :=
      fun h' => hne ((topV_split hf).symm.trans h')
    have hX' : ∀ e ∈ (y, z) :: (.app x z, .app y z) :: L1, CLe X e.2 := by
      intro e he
      have hz := hX _ List.mem_cons_self
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact hz
      · exact hz.trans (clt_app y z).le
      · exact hX e (List.mem_cons_of_mem _ he)
    obtain ⟨f', g', z', w', hm, h2, h3, h4, h5, h6, h7⟩ := ih (CB_splitL hf c1) c2 hb hX' hne' rfl
    exact ⟨f', g', z', w', hm, h2, h3, h4, h5.conv_right (topV_split hf), h6, h7⟩
  | stuckL _ _ _ _ => cases hres
  | @splitR f z g w a b L1 L2 res _ _ _ hg _ ih =>
    subst hres
    have hne' : ¬ Conv (topV ((f, z) :: L1)) (topV ((b, w) :: (.app a w, .app b w) :: L2)) :=
      fun h' => hne (h'.trans (topV_split hg))
    obtain ⟨f', g', z', w', hm, h2, h3, h4, h5, h6, h7⟩ := ih c1 (CB_splitL hg c2) hb hX hne' rfl
    exact ⟨f', g', z', w', hm, h2, h3, h4, h5, h6.conv_right (topV_split hg), h7⟩
  | stuckR _ _ _ _ => cases hres

theorem initB_above'' {x t : STerm} (h : Above x t) :
    ∃ f M, initB t = initB x ++ (f, x) :: M ∧ ∀ e ∈ (f, x) :: M, SufEq x e.2 := by
  induction h with
  | one f =>
    refine ⟨f, [], initB_app f x, fun _e he => ?_⟩
    simp only [List.mem_singleton] at he
    subst he; exact Or.inl rfl
  | @more f Y hY ih =>
    obtain ⟨g, M, hM, hall⟩ := ih
    refine ⟨g, M ++ [(f, Y)], by rw [initB_app, hM]; simp, fun e he => ?_⟩
    rw [← List.cons_append] at he
    rcases List.mem_append.1 he with he | he
    · exact hall e he
    · simp only [List.mem_singleton] at he
      subst he; exact Or.inr hY

theorem clash_above {P Q X : STerm} (hE : E P Q) (hne : ¬ Conv P Q) (hXP : CLe X P) (hXQ : CLe X Q) :
    ∃ L L' W W', E L L' ∧ ¬ Conv L L' ∧ Conv W W' ∧ BT L L' ∧
      CLe (.app L W) P ∧ CLe (.app L' W') Q ∧ CLe X W := by
  obtain ⟨x1, p1, hx1, hp1, hs1⟩ := hXP
  obtain ⟨x2, q1, hx2, hq1, hs2⟩ := hXQ
  obtain ⟨q2, hs2', hq2⟩ := replace_suffix hs2 (hx2.trans hx1.symm)
  have hPQ : ¬ Conv p1 q2 := fun h => hne (hp1.symm.trans (h.trans (hq2.symm.trans hq1)))
  have hE' : E p1 q2 := (E_of_conv hp1).trans' (hE.trans' (E_of_conv (hq1.symm.trans hq2)))
  rcases hs1 with rfl | hab1
  ·
    exact (hPQ (E_chain ⟨x1, q2, .refl _, .refl _, hs2'⟩ (CLe.refl q2) hE')).elim
  rcases hs2' with rfl | hab2
  · exact (hPQ (E_chain (CLe.refl p1) ⟨x1, p1, .refl _, .refl _, Or.inr hab1⟩ hE')).elim
  obtain ⟨f, M1, hM1, hb1⟩ := initB_above'' hab1
  obtain ⟨g, M2, hM2, -⟩ := initB_above'' hab2
  obtain ⟨ps, hrow, hps⟩ := E_run hE'
  rw [hM1, hM2] at hrow
  obtain ⟨res', hrow', hres⟩ := row_append (initB x1) hrow
  cases res' with
  | none => cases hres
  | some ps' =>
    simp only [Option.map_some, Option.some.injEq] at hres
    have c1 : CB ((f, x1) :: M1) := by
      have := CB_initB p1; rw [hM1] at this; exact CB_append_right _ this
    have c2 : CB ((g, x1) :: M2) := by
      have := CB_initB q2; rw [hM2] at this; exact CB_append_right _ this
    have t1 : topV ((f, x1) :: M1) = p1 := by
      rw [← topV_append (initB x1) (List.cons_ne_nil _ _), ← hM1, topV_initB]
    have t2 : topV ((g, x1) :: M2) = q2 := by
      rw [← topV_append (initB x1) (List.cons_ne_nil _ _), ← hM2, topV_initB]
    have hX : ∀ e ∈ (f, x1) :: M1, CLe x1 e.2 :=
      fun e he => ⟨x1, e.2, .refl _, .refl _, hb1 e he⟩
    obtain ⟨f', g', z, w, hm, h2, h3, h4, h5, h6, h7⟩ :=
      row_first' hrow' c1 c2 (Conv.refl x1) hX (by rw [t1, t2]; exact hPQ)
    rw [t1] at h5
    rw [t2] at h6
    refine ⟨f', g', z, w, hps _ (by rw [hres]; exact List.mem_append_right _ hm), h2, h3, h4,
      h5.conv_right hp1, h6.conv_right (hq2.symm.trans hq1), h7.conv_left hx1⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem CLt.conv_left {X X' T : STerm} (h : CLt X T) (hX : Conv X X') : CLt X' T := by
  obtain ⟨x, t, h1, h2, h3⟩ := h
  exact ⟨x, t, h1.trans hX, h2, h3⟩

theorem CLt.conv_right {X T T' : STerm} (h : CLt X T) (hT : Conv T T') : CLt X T' := by
  obtain ⟨x, t, h1, h2, h3⟩ := h
  exact ⟨x, t, h1, h2.trans hT, h3⟩

theorem Above.clt {x t : STerm} (h : Above x t) : CLt x t := ⟨x, t, .refl _, .refl _, h⟩

theorem SufEq.cle {x t : STerm} (h : SufEq x t) : CLe x t := ⟨x, t, .refl _, .refl _, h⟩

def Inv (b t : STerm) : Prop :=
  ∀ u, Above b u → Above u t → ∃ d v, CLe b v ∧ CLt v u ∧ CLe (.app (.app d v) u) t

theorem Inv.conv_top {b t t' : STerm} (h : Inv b t) (hc : Conv t t') :
    ∀ u, Above b u → Above u t → ∃ d v, CLe b v ∧ CLt v u ∧ CLe (.app (.app d v) u) t' := by
  intro u h1 h2
  obtain ⟨d, v, a1, a2, a3⟩ := h u h1 h2
  exact ⟨d, v, a1, a2, a3.conv_right hc⟩

theorem Above.app_inv {u g w : STerm} (h : Above u (.app g w)) : SufEq u w := by
  cases h with
  | one => exact Or.inl rfl
  | more _ h => exact Or.inr h

theorem Above.not_both {b u : STerm} (h1 : Above b u) (h2 : SufEq u b) : False :=
  absurd (lt_of_lt_of_le h1.leaves_lt h2.leaves_le) (lt_irrefl _)

theorem classify : ∀ {b t0 : STerm}, Above b t0 → ∀ {s'}, Red t0 s' →
    ∃ b', (b' = b ∨ Red b b') ∧ Above b' s' ∧ ∀ u', Above b' u' → SufEq u' s' →
      (∃ u, Above b u ∧ SufEq u t0 ∧ Conv u u') ∨
      (∃ x y w, SufEq b' w ∧ u' = .app y w ∧ SufEq (.app (.app x w) u') s')
  | b, _, .one g, s', r => by
    have hc : Conv (.app g b) s' := .step r
    cases r with
    | redex x y _ =>
      refine ⟨b, Or.inl rfl, .more _ (.one _), fun u' h1 h2 => ?_⟩
      rcases h2 with rfl | h2
      · exact Or.inl ⟨_, .one _, Or.inl rfl, hc⟩
      · rcases h2.app_inv with rfl | h3
        · exact Or.inr ⟨x, y, b, Or.inl rfl, rfl, Or.inl rfl⟩
        · exact (h1.not_both h3.app_inv).elim
    | appL r =>
      refine ⟨b, Or.inl rfl, .one _, fun u' h1 h2 => ?_⟩
      rcases h2 with rfl | h2
      · exact Or.inl ⟨_, .one _, Or.inl rfl, hc⟩
      · exact (h1.not_both h2.app_inv).elim
    | appR r =>
      refine ⟨_, Or.inr r, .one _, fun u' h1 h2 => ?_⟩
      rcases h2 with rfl | h2
      · exact Or.inl ⟨_, .one _, Or.inl rfl, hc⟩
      · exact (h1.not_both h2.app_inv).elim
  | b, _, .more g hs, s', r => by
    rename_i s0
    have hc : Conv (.app g s0) s' := .step r
    cases r with
    | redex x y _ =>
      refine ⟨b, Or.inl rfl, .more _ (.more _ hs), fun u' h1 h2 => ?_⟩
      rcases h2 with rfl | h2
      · exact Or.inl ⟨_, .more _ hs, Or.inl rfl, hc⟩
      · rcases h2.app_inv with rfl | h3
        · exact Or.inr ⟨x, y, s0, Or.inr hs, rfl, Or.inl rfl⟩
        · exact Or.inl ⟨u', h1, Or.inr (h3.app_inv.app _), .refl _⟩
    | appL r =>
      refine ⟨b, Or.inl rfl, .more _ hs, fun u' h1 h2 => ?_⟩
      rcases h2 with rfl | h2
      · exact Or.inl ⟨_, .more _ hs, Or.inl rfl, hc⟩
      · exact Or.inl ⟨u', h1, Or.inr (h2.app_inv.app _), .refl _⟩
    | @appR _ _ s1 r =>
      obtain ⟨b', hb', hab', hcl⟩ := classify hs r
      refine ⟨b', hb', .more _ hab', fun u' h1 h2 => ?_⟩
      rcases h2 with rfl | h2
      · exact Or.inl ⟨_, .more _ hs, Or.inl rfl, hc⟩
      · rcases hcl u' h1 h2.app_inv with ⟨u, a1, a2, a3⟩ | ⟨x, y, w, a1, a2, a3⟩
        · exact Or.inl ⟨u, a1, Or.inr (a2.app _), a3⟩
        · exact Or.inr ⟨x, y, w, a1, a2, Or.inr (a3.app _)⟩

theorem conv_red_or {b b' : STerm} (h : b' = b ∨ Red b b') : Conv b b' := by
  rcases h with rfl | h
  · exact .refl _
  · exact .step h

theorem inv_step {b t t' : STerm} (hb : Above b t) (hI : Inv b t) (r : Red t t') :
    ∃ b', (b' = b ∨ Red b b') ∧ Above b' t' ∧ Inv b' t' := by
  obtain ⟨b', hb', hab', hcl⟩ := classify hb r
  refine ⟨b', hb', hab', fun u' h1 h2 => ?_⟩
  rcases hcl u' h1 (Or.inr h2) with ⟨u, a1, a2, a3⟩ | ⟨x, y, w, a1, rfl, a3⟩
  · rcases a2 with rfl | a2
    · exact absurd (a3.symm.trans (Conv.step r)) (not_conv_above h2)
    obtain ⟨d, v, c1, c2, c3⟩ := hI u a1 a2
    exact ⟨d, v, c1.conv_left (conv_red_or hb'), c2.conv_right a3,
      (c3.conv_left (conv_app (.refl _) a3)).conv_right (.step r)⟩
  · exact ⟨x, w, a1.cle, clt_app _ _, a3.cle⟩

theorem inv_star {b t c : STerm} (hb : Above b t) (hI : Inv b t) (r : RedStar t c) :
    ∃ b', RedStar b b' ∧ Above b' c ∧ Inv b' c := by
  induction r with
  | refl => exact ⟨b, .refl, hb, hI⟩
  | tail _ r ih =>
    obtain ⟨b1, h1, h2, h3⟩ := ih
    obtain ⟨b2, h4, h5, h6⟩ := inv_step h2 h3 r
    refine ⟨b2, ?_, h5, h6⟩
    rcases h4 with rfl | h4
    · exact h1
    · exact h1.tail h4

theorem inv_init (f z : STerm) : Inv z (.app f z) :=
  fun _ h1 h2 => (h1.not_both h2.app_inv).elim

theorem fact1b {f z r : STerm} (hzr : CLt z r) (hr : CLt r (.app f z)) :
    ∃ d v, CLe z v ∧ CLt v r ∧ CLe (.app (.app d v) r) (.app f z) := by
  have hz : CLe z (.app f z) := hzr.le.trans hr.le
  obtain ⟨t, ht, hall⟩ := expose (T := .app f z) [z, r] (fun Y hY => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl
    · exact hz
    · exact hr.le)
  obtain ⟨z1, hz1, hs1⟩ := hall z (by simp)
  obtain ⟨r1, hr1, hs2⟩ := hall r (by simp)
  obtain ⟨c, h1, h2⟩ := conv_iff_join.1 ht
  obtain ⟨z2, r2, hz2, hr2, hs3, hs4⟩ := track2 hs1 (Or.inl rfl) h1
  obtain ⟨r3, hr3, hs5⟩ := down_red_star' hs2 h1
  obtain ⟨b', hb1, hb2, hb3⟩ := inv_star (.one f) (inv_init f z) h2
  have hzc : Conv z2 b' :=
    ((conv_of_reflTransGen hz2).symm.trans hz1).trans (conv_of_reflTransGen hb1)
  have e := suffix_conv_eq (hs3.trans hs4) (Or.inr hb2) hzc
  subst e
  have hrr : Conv r3 r := (conv_of_reflTransGen hr3).symm.trans hr1
  have hzz : Conv z2 z := (conv_of_reflTransGen hb1).symm
  have hcf : Conv c (.app f z) := (conv_of_reflTransGen h2).symm

  have k1 : ∀ a, Conv a z → Conv a r → False := fun a h1 h2 =>
    CLt.irrefl _ (hzr.trans_le ((CLe.refl a).conv_left h2 |>.conv_right h1))
  have hab : Above z2 r3 := by
    rcases sufEq_total (hs3.trans hs4) hs5 with h | h
    · rcases h with e | h
      · exact (k1 z2 hzz (e ▸ hrr)).elim
      · exact h
    · exact (CLt.irrefl _ (hzr.trans_le (h.cle.conv_left hrr |>.conv_right hzz))).elim
  have hrc : Above r3 c := by
    rcases hs5 with e | h
    · exact (CLt.irrefl _ (hr.trans_le ((CLe.refl r3).conv_left (e ▸ hcf) |>.conv_right hrr))).elim
    · exact h
  obtain ⟨d, v, c1, c2, c3⟩ := hb3 r3 hab hrc
  exact ⟨d, v, c1.conv_left hzz, c2.conv_right hrr,
    (c3.conv_left (conv_app (.refl _) hrr)).conv_right hcf⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem rayStep_s {y : STerm} : ¬ RayStep y .s := fun ⟨x, h⟩ => by
  have := heval_to_s' h
  cases HEval.deterministic h .s

theorem rayN_s : ∀ (k : ℕ) {e : STerm}, RayN k .s e → e = .s
  | 0, _, h => h.symm
  | _ + 1, _, ⟨_, h, _⟩ => (rayStep_s h).elim

theorem RayConv.of_s {e : STerm} (h : RayConv .s e) : Conv e .s := by
  obtain ⟨k, p0, hk, hc⟩ := h
  rw [rayN_s k hk] at hc
  exact hc.symm

theorem rayConv_s_iff {f : STerm} : RayConv f .s ↔ RayReach f .s := by
  constructor
  · rintro ⟨k, p0, hk, hc⟩
    rw [conv_s_iff.1 hc] at hk
    exact rayReach_iff.2 ⟨k, hk⟩
  · intro h
    obtain ⟨k, hk⟩ := rayReach_iff.1 h
    exact ⟨k, _, hk, .refl _⟩

theorem S_sufEq : ∀ t : STerm, SufEq .s t
  | .s => Or.inl rfl
  | .app _ t => Or.inr ((S_sufEq t).app _)

theorem S_le (t : STerm) : CLe .s t := (S_sufEq t).cle

theorem rayConv_conv {f f' e : STerm} (h : RayConv f e) (hc : Conv f f') : RayConv f' e := by
  obtain ⟨k, p0, hk, hp⟩ := h
  obtain ⟨y', h1, h2⟩ := rayN_conv k hc.symm hk
  exact ⟨k, y', h1, h2.trans hp⟩

theorem cold_iff {v : STerm} : Cold v ↔ ¬ RayConv v .s := by
  unfold Cold
  rw [rayConv_s_iff]

theorem cold_conv {v v' : STerm} (h : Cold v) (hc : Conv v v') : Cold v' := by
  rw [cold_iff] at h ⊢
  exact fun h' => h (rayConv_conv h' hc.symm)

theorem warm_down {v f : STerm} (hvf : CLe v f) (hf : RayConv f .s) : RayConv v .s := by
  obtain ⟨k, p0, hk, hp⟩ := hf
  obtain ⟨j, u, hj, hu, huv⟩ := ray_visits k hk ((S_le v).conv_left hp.symm) hvf
  obtain ⟨u', hu', hrest⟩ := RayN.split (k := j) (l := k - j) (by rw [Nat.add_sub_cancel' hj]; exact hk)
  cases RayN.det hu hu'
  obtain ⟨y', h1, h2⟩ := rayN_conv (k - j) huv.symm hrest
  exact ⟨k - j, y', h1, h2.trans hp⟩

theorem cold_up {v f : STerm} (hv : Cold v) (hvf : CLe v f) : Cold f := by
  rw [cold_iff] at hv ⊢
  exact fun h => hv (warm_down hvf h)

theorem meet_S {c a : STerm} (h1 : CLe (.app .s c) (.app a c) ∨ CLe (.app a c) (.app .s c)) :
    RayConv a .s := by
  rcases h1 with h | h
  · obtain ⟨e, he1, he2, -⟩ := fact2 (clt_app _ _) (CLe.refl _) h
    exact he2.conv he1.of_s
  · obtain ⟨e, he1, he2, -⟩ := fact2 (clt_app _ _) h (CLe.refl _)
    exact he2.conv he1.of_s

theorem heavy_cold {X c p : STerm} (hX : Cold X) (h : CLe (.app .s c) (.app p X)) : CLe c X := by
  have hc : CLt c (.app p X) := (clt_app _ _).trans_le h
  rcases CLe.total hc.le (clt_app p X).le with h1 | h1
  · exact h1
  by_cases hcx : Conv X c
  · exact (CLe.refl X).conv_left hcx
  obtain ⟨d, v, c1, c2, c3⟩ := fact1b (CLt_of_CLe_not_conv h1 hcx) hc
  have hw : RayConv (.app d v) .s := meet_S (CLe.total h c3)
  exact absurd hw (cold_iff.1 (cold_up hX (c1.trans (clt_app d v).le)))

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem not_red_to_s {a : STerm} : ¬ Red a .s := fun h => by cases h

theorem not_red_to_tower : ∀ (k : ℕ) {a : STerm}, ¬ Red a (tower k)
  | 0, _, h => not_red_to_s h
  | k + 1, _, h => by
    cases h with
    | appL r => exact not_red_to_s r
    | appR r => exact not_red_to_tower k r

theorem redStar_to_tower {k : ℕ} {a : STerm} (h : RedStar a (tower k)) : a = tower k := by
  rcases h.cases_tail with e | ⟨b, -, r⟩
  · exact e.symm
  · exact (not_red_to_tower k r).elim

theorem nf_redStar {t c : STerm} (ht : NF t) (h : RedStar t c) : c = t := by
  rcases h.cases_head with e | ⟨b, r, -⟩
  · exact e.symm
  · exact (ht _ r).elim

theorem nf_s : NF .s := fun _ h => by cases h

theorem nf_Sxy {x y : STerm} (hx : NF x) (hy : NF y) : NF (.app (.app .s x) y) := fun _ h => by
  cases h with
  | appL r =>
    cases r with
    | appL r => cases r
    | appR r => exact hx _ r
  | appR r => exact hy _ r

theorem nf_Sx {x : STerm} (hx : NF x) : NF (.app .s x) := fun _ h => by
  cases h with
  | appL r => cases r
  | appR r => exact hx _ r

theorem nf_tower : ∀ k, NF (tower k)
  | 0 => nf_s
  | k + 1 => nf_Sx (nf_tower k)

theorem conv_nf {x t : STerm} (ht : NF t) (h : Conv x t) : RedStar x t := by
  obtain ⟨c, h1, h2⟩ := conv_iff_join.1 h
  rw [nf_redStar ht h2] at h1
  exact h1

theorem conv_tower {x : STerm} {k : ℕ} (h : Conv x (tower k)) : x = tower k :=
  redStar_to_tower (conv_nf (nf_tower k) h)

theorem isTower_conv {x x' : STerm} (h : IsTower x) (hc : Conv x x') : IsTower x' := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k, conv_tower hc.symm⟩

theorem sufEq_tower : ∀ (k : ℕ) {d : STerm}, SufEq d (tower k) → IsTower d
  | k, _, Or.inl rfl => ⟨k, rfl⟩
  | 0, _, Or.inr h => by cases h
  | k + 1, _, Or.inr h => sufEq_tower k h.app_inv

theorem cut_tower {d : STerm} {k : ℕ} (h : CLe d (tower k)) : ∃ j, Conv d (tower j) := by
  obtain ⟨d0, t0, hd, ht, hs⟩ := h
  have r := conv_nf (nf_tower k) ht
  obtain ⟨d1, h1, h2⟩ := down_red_star' hs r
  obtain ⟨j, rfl⟩ := sufEq_tower k h2
  exact ⟨j, hd.symm.trans (conv_of_reflTransGen h1)⟩

theorem heval_Sx_lit {f x : STerm} (h : HEval f (.app .s x)) : f = .app .s x := heval_to_Sx h x rfl

theorem ready_tower : ∀ k, Ready (tower k)
  | 0 => Or.inl rfl
  | _ + 1 => Or.inr (Or.inl ⟨_, rfl⟩)

theorem ready_conv {t t' : STerm} (hc : Conv t t') (h : Ready t) : Ready t' := by
  rcases h with rfl | ⟨x, rfl⟩ | ⟨k, b, hb⟩
  · exact Or.inl (conv_s_iff.1 hc.symm)
  · obtain ⟨x', h1, -⟩ := heval_conv_un hc (heval_Sb x)
    exact Or.inr (Or.inl ⟨x', heval_Sx_lit h1⟩)
  · obtain ⟨x', y', h1, h2, -⟩ := heval_conv_bin hc hb
    rw [conv_tower h2.symm] at h1
    exact Or.inr (Or.inr ⟨k, y', h1⟩)

theorem ready_Sxy_iff {x y : STerm} : Ready (.app (.app .s x) y) ↔ IsTower x := by
  constructor
  · rintro (h | ⟨_, h⟩ | ⟨k, b, h⟩)
    · cases h
    · cases h
    · cases HEval.deterministic h (heval_lit x y)
      exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact Or.inr (Or.inr ⟨k, y, heval_lit _ _⟩)

inductive LightL : STerm → Prop
  | s : LightL .s
  | tw (k : ℕ) {t : STerm} : LightL t → LightL (.app (.app .s (tower k)) t)

def Light (t : STerm) : Prop := ∃ t0, LightL t0 ∧ Conv t t0

def Heavy (t : STerm) : Prop := ¬ Light t

theorem LightL.nf {t : STerm} (h : LightL t) : NF t := by
  induction h with
  | s => exact nf_s
  | tw k _ ih => exact nf_Sxy (nf_tower k) ih

theorem LightL.suffix {t : STerm} (h : LightL t) : ∀ {d}, SufEq d t → LightL d := by
  induction h with
  | s =>
    intro d hd
    rcases hd with rfl | hd
    · exact .s
    · cases hd
  | tw j ht ih =>
    intro d hd
    rcases hd with rfl | hd
    · exact .tw j ht
    · exact ih hd.app_inv

theorem Light.conv {t t' : STerm} (h : Light t) (hc : Conv t t') : Light t' := by
  obtain ⟨t0, h1, h2⟩ := h
  exact ⟨t0, h1, hc.symm.trans h2⟩

theorem light_down {d L : STerm} (hL : Light L) (h : CLe d L) : Light d := by
  obtain ⟨L0, hL0, hc⟩ := hL
  obtain ⟨d0, t0, hd, ht, hs⟩ := h
  have r := conv_nf hL0.nf (ht.trans hc)
  obtain ⟨d1, h1, h2⟩ := down_red_star' hs r
  exact ⟨d1, hL0.suffix h2, hd.symm.trans (conv_of_reflTransGen h1)⟩

theorem heavy_up {X Y : STerm} (hX : Heavy X) (h : CLe X Y) : Heavy Y :=
  fun hY => hX (light_down hY h)

theorem heavy_conv {X Y : STerm} (hX : Heavy X) (h : Conv X Y) : Heavy Y :=
  fun hY => hX (hY.conv h.symm)

def Protected (X : STerm) : Prop := ∃ d, CLe d X ∧ ¬ Ready d

theorem Protected.up {X Y : STerm} (h : Protected X) (hXY : CLe X Y) : Protected Y := by
  obtain ⟨d, h1, h2⟩ := h
  exact ⟨d, h1.trans hXY, h2⟩

theorem Protected.conv {X Y : STerm} (h : Protected X) (hc : Conv X Y) : Protected Y :=
  h.up ((CLe.refl X).conv_right hc)

theorem protected_wide {X : STerm} (h : Protected X) : ¬ IsTower X := by
  rintro ⟨k, rfl⟩
  obtain ⟨d, h1, h2⟩ := h
  obtain ⟨j, hj⟩ := cut_tower h1
  exact h2 (ready_conv hj.symm (ready_tower j))

theorem not_ready_of {t x y : STerm} (h : HEval t (.app (.app .s x) y)) (hx : ¬ IsTower x) :
    ¬ Ready t := fun hr =>
  hx (ready_Sxy_iff.1 (ready_conv (conv_of_reflTransGen h.redStar) hr))

theorem light_or_protected : ∀ (k : ℕ) {X : STerm}, RayN k X .s → Light X ∨ Protected X
  | 0, _, h => by
    have e : _ = _ := h
    subst e
    exact Or.inl ⟨_, .s, .refl _⟩
  | k + 1, X, ⟨y, ⟨x, hx⟩, hk⟩ => by
    have hXc : Conv X (.app (.app .s x) y) := conv_of_reflTransGen hx.redStar
    rcases light_or_protected k hk with hy | hy
    · by_cases ht : IsTower x
      · obtain ⟨j, rfl⟩ := ht
        obtain ⟨y0, hy0, hc⟩ := hy
        exact Or.inl ⟨_, .tw j hy0, hXc.trans (conv_appR hc)⟩
      · exact Or.inr ⟨X, CLe.refl _, not_ready_of hx ht⟩
    · exact Or.inr (hy.up (rayStep_le ⟨x, hx⟩).le)

theorem warm_heavy_protected {X : STerm} (hX : Heavy X) (hw : ¬ Cold X) : Protected X := by
  rw [cold_iff, not_not] at hw
  obtain ⟨k, hk⟩ := rayReach_iff.1 (rayConv_s_iff.1 hw)
  rcases light_or_protected k hk with h | h
  · exact (hX h).elim
  · exact h

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def Mv (f p : STerm) : Prop :=
  ∃ a b, HEval f (.app (.app .s a) b) ∧ (Conv p b ∨ (Conv p a ∧ CLe a b))

def Prec (p f : STerm) : Prop := ∃ p0, ReflTransGen Mv f p0 ∧ Conv p0 p

theorem head_lt {f a b : STerm} (h : HEval f (.app (.app .s a) b)) : CLt b f := rayStep_le ⟨a, h⟩

theorem mv_le {f p : STerm} (h : Mv f p) : CLe p f := by
  obtain ⟨a, b, hh, h1 | ⟨h1, h2⟩⟩ := h
  · exact (head_lt hh).le.conv_left h1.symm
  · exact (h2.trans (head_lt hh).le).conv_left h1.symm

theorem mvs_le {f p : STerm} (h : ReflTransGen Mv f p) : CLe p f := by
  induction h with
  | refl => exact CLe.refl _
  | tail _ h ih => exact (mv_le h).trans ih

theorem prec_le {p f : STerm} (h : Prec p f) : CLe p f := by
  obtain ⟨p0, h1, h2⟩ := h
  exact (mvs_le h1).conv_left h2

theorem mv_conv {f f' p : STerm} (hc : Conv f f') (h : Mv f p) : Mv f' p := by
  obtain ⟨a, b, hh, hm⟩ := h
  obtain ⟨a', b', h1, h2, h3⟩ := heval_conv_bin hc hh
  refine ⟨a', b', h1, ?_⟩
  rcases hm with hm | ⟨hm, hl⟩
  · exact Or.inl (hm.trans h3)
  · exact Or.inr ⟨hm.trans h2, (hl.conv_left h2).conv_right h3⟩

theorem rayN_mvs : ∀ (k : ℕ) {f p : STerm}, RayN k f p → ReflTransGen Mv f p
  | 0, _, _, h => by
    have e : _ = _ := h
    subst e
    exact .refl
  | k + 1, _, _, ⟨y, ⟨x, hx⟩, hk⟩ => .head ⟨x, y, hx, Or.inl (.refl _)⟩ (rayN_mvs k hk)

theorem RayConv.prec {f p : STerm} (h : RayConv f p) : Prec p f := by
  obtain ⟨k, p0, hk, hc⟩ := h
  exact ⟨p0, rayN_mvs k hk, hc⟩

inductive InK (X : STerm) : STerm → Prop
  | base : InK X X
  | left (p : STerm) : InK X (.app p X)
  | prodK {A B : STerm} : InK X A → InK X B → InK X (.app A B)
  | prodP {A B : STerm} : Protected A → CLe A X → InK X B → InK X (.app A B)
  | conv {a b : STerm} : InK X a → Conv a b → InK X b

theorem InK.prot {X t : STerm} (hX : Protected X) (h : InK X t) : Protected t ∧ CLe X t := by
  induction h with
  | base => exact ⟨hX, CLe.refl _⟩
  | left p => exact ⟨hX.up (clt_app _ _).le, (clt_app _ _).le⟩
  | prodK _ _ _ ih => exact ⟨ih.1.up (clt_app _ _).le, ih.2.trans (clt_app _ _).le⟩
  | prodP _ _ _ ih => exact ⟨ih.1.up (clt_app _ _).le, ih.2.trans (clt_app _ _).le⟩
  | conv _ hc ih => exact ⟨ih.1.conv hc, ih.2.conv_right hc⟩

theorem qseq_K {X a c : STerm} (ha : InK X a) (hc : InK X c) :
    ∀ j, InK X (qseq a c j) ∧ InK X (qseq a c (j + 1))
  | 0 => ⟨ha, hc⟩
  | j + 1 => ⟨(qseq_K ha hc j).2, .prodK (qseq_K ha hc j).1 (qseq_K ha hc j).2⟩

def HeadC (A c : STerm) : Prop := HEval A (.app .s c) ∨ ∃ k, HEval A (.app (.app .s (tower k)) c)

theorem HeadC.conv {A A' c' : STerm} (hc : Conv A A') (h : HeadC A' c') :
    ∃ c, HeadC A c ∧ Conv c c' := by
  rcases h with h | ⟨k, h⟩
  · obtain ⟨c, h1, h2⟩ := heval_conv_un hc.symm h
    exact ⟨c, Or.inl h1, h2.symm⟩
  · obtain ⟨x, c, h1, h2, h3⟩ := heval_conv_bin hc.symm h
    rw [conv_tower h2.symm] at h1
    exact ⟨c, Or.inr ⟨k, h1⟩, h3.symm⟩

theorem HeadC.ready {A c : STerm} (h : HeadC A c) : Ready A := by
  rcases h with h | ⟨k, h⟩
  · exact Or.inr (Or.inl ⟨c, heval_Sx_lit h⟩)
  · exact Or.inr (Or.inr ⟨k, c, h⟩)

theorem HeadC.lt {A c : STerm} (h : HeadC A c) : CLt c A := by
  rcases h with h | ⟨k, h⟩
  · rw [heval_Sx_lit h]; exact clt_app _ _
  · exact head_lt h

theorem HeadC.imm {A c d : STerm} (h : HeadC A c) (h1 : CLt c d) (h2 : CLe d A) : Conv d A := by
  rcases h with h | ⟨k, h⟩
  · rw [heval_Sx_lit h] at h2 ⊢
    obtain ⟨k, p, hk, hp⟩ := fact1 h1 h2
    rw [rayN_s k hk] at hp
    exact CLe.antisymm h2 hp
  · exact imm_succ h h1 h2

theorem HeadC.prot {A c : STerm} (h : HeadC A c) (hA : Protected A) : Protected c := by
  obtain ⟨d, h1, h2⟩ := hA
  rcases CLe.total h1 h.lt.le with h3 | h3
  · exact ⟨d, h3, h2⟩
  · by_cases hc : Conv c d
    · exact ⟨d, (CLe.refl c).conv_left hc, h2⟩
    · exact (h2 (ready_conv (h.imm (CLt_of_CLe_not_conv h3 hc) h1).symm h.ready)).elim

theorem headC_tower_app (j : ℕ) {X c : STerm} (h : HeadC (.app (tower j) X) c) : c = X := by
  rcases j with _ | j
  · rcases h with h | ⟨k, h⟩
    · cases HEval.deterministic h (heval_Sb X); rfl
    · cases HEval.deterministic h (heval_Sb X)
  · rcases h with h | ⟨k, h⟩
    · cases HEval.deterministic h (heval_lit (tower j) X)
    · have e := HEval.deterministic h (heval_lit (tower j) X)
      injection e with _ e

theorem obsP {X A c : STerm} (hX : Protected X) (hA : InK X A ∨ (Protected A ∧ CLe A X))
    (h : HeadC A c) : CLe c X ∧ Protected c := by
  rcases hA with hA | ⟨hA, hAX⟩
  · induction hA generalizing c with
    | base => exact ⟨h.lt.le, h.prot hX⟩
    | left p =>
      have hw := protected_wide hX
      obtain ⟨j, rfl⟩ := (ready_app_iff hw).1 h.ready
      cases headC_tower_app j h
      exact ⟨CLe.refl _, hX⟩
    | @prodK A B hA hB _ _ =>
      exact ((protected_wide (hA.prot hX).1)
        ((ready_app_iff (protected_wide (hB.prot hX).1)).1 h.ready)).elim
    | @prodP A B hA _ hB _ =>
      exact ((protected_wide hA) ((ready_app_iff (protected_wide (hB.prot hX).1)).1 h.ready)).elim
    | conv _ hc ih =>
      obtain ⟨c0, h1, h2⟩ := h.conv hc
      obtain ⟨i1, i2⟩ := ih h1
      exact ⟨i1.conv_left h2, i2.conv h2⟩
  · exact ⟨h.lt.le.trans hAX, h.prot hA⟩

theorem not_wide_s : IsTower .s := ⟨0, rfl⟩

theorem mv_prod {X A B p : STerm} (hX : Protected X) (hA : InK X A ∨ (Protected A ∧ CLe A X))
    (hB : InK X B) (h : Mv (.app A B) p) : InK X p ∨ CLe p X := by
  obtain ⟨a, b, hh, hm⟩ := h
  have hBw := protected_wide (hB.prot hX).1
  have hAp : Protected A := by
    rcases hA with hA | ⟨hA, -⟩
    · exact (hA.prot hX).1
    · exact hA
  rcases ready_of_has_head hBw hh with rfl | ⟨x, rfl⟩ | ⟨k, b0, hb0⟩
  · exact ((protected_wide hAp) not_wide_s).elim
  · have e := HEval.deterministic hh (heval_lit _ _)
    simp only [STerm.app.injEq] at e
    obtain ⟨⟨-, rfl⟩, rfl⟩ := e
    rcases hm with hm | ⟨hm, -⟩
    · exact Or.inl (.conv hB hm.symm)
    · exact Or.inr ((obsP hX hA (Or.inl (heval_Sb _))).1.conv_left hm.symm)
  · obtain ⟨i1, i2⟩ := obsP hX hA (Or.inr ⟨k, hb0⟩)
    have hq := qseq_K hB (.prodP i2 i1 hB) k
    cases HEval.deterministic hh (heval_tower_app hb0)
    rcases hm with hm | ⟨hm, -⟩
    · exact Or.inl (.conv hq.2 hm.symm)
    · exact Or.inl (.conv hq.1 hm.symm)

theorem mv_K {X f : STerm} (hX : Protected X) (hf : InK X f) {p : STerm} (h : Mv f p) :
    InK X p ∨ CLe p X := by
  induction hf generalizing p with
  | base => exact Or.inr (mv_le h)
  | left p0 =>
    obtain ⟨a, b, hh, hm⟩ := h
    have hw := protected_wide hX
    rcases ready_of_has_head hw hh with rfl | ⟨x, rfl⟩ | ⟨k, b0, hb0⟩
    · cases HEval.deterministic hh (heval_Sb X)
    · have e := HEval.deterministic hh (heval_lit _ _)
      simp only [STerm.app.injEq] at e
      obtain ⟨⟨-, rfl⟩, rfl⟩ := e
      rcases hm with hm | ⟨hm, hl⟩
      · exact Or.inl (.conv .base hm.symm)
      · exact Or.inr (hl.conv_left hm.symm)
    · have hq := qseq_K (X := X) .base (.left b0) k
      cases HEval.deterministic hh (heval_tower_app hb0)
      rcases hm with hm | ⟨hm, -⟩
      · exact Or.inl (.conv hq.2 hm.symm)
      · exact Or.inl (.conv hq.1 hm.symm)
  | prodK hA hB _ _ => exact mv_prod hX (Or.inl hA) hB h
  | prodP hA hAX hB _ => exact mv_prod hX (Or.inr ⟨hA, hAX⟩) hB h
  | conv _ hc ih => exact ih (mv_conv hc.symm h)

theorem mvs_K {X f p : STerm} (hX : Protected X) (hf : InK X f) (h : ReflTransGen Mv f p) :
    InK X p ∨ CLe p X := by
  induction h with
  | refl => exact Or.inl hf
  | tail _ h ih =>
    rcases ih with ih | ih
    · exact mv_K hX ih h
    · exact Or.inr ((mv_le h).trans ih)

theorem heavy1 {X c p : STerm} (hX : Heavy X) (h : Prec (.app .s c) (.app p X)) : CLe c X := by
  by_cases hc : Cold X
  · exact heavy_cold hc (prec_le h)
  have hP := warm_heavy_protected hX hc
  obtain ⟨p0, h1, h2⟩ := h
  rcases mvs_K hP (.left p) h1 with h3 | h3
  · obtain ⟨c', h4, h5⟩ := heval_conv_un h2.symm (heval_Sb c)
    exact (obsP hP (Or.inl h3) (Or.inl h4)).1.conv_left h5.symm
  · exact (clt_app _ _).le.trans ((CLe.refl _).conv_left h2 |>.trans h3)

theorem rayN_Sb : ∀ (k : ℕ) {a e : STerm}, RayN k (.app .s a) e → e = .app .s a
  | 0, _, _, h => h.symm
  | _ + 1, a, _, ⟨y, h, _⟩ => (not_rayStep_Sb a y h).elim

theorem heavy2 {X a b p : STerm} (hX : Heavy X) (h : CLe (.app (.app .s a) b) (.app p X))
    (hXb : CLt X b) : CLt a b := by
  have hb : CLt b (.app p X) := (clt_app _ _).trans_le h
  obtain ⟨d, v, c1, c2, c3⟩ := fact1b hXb hb
  have hray : RayConv (.app d v) (.app .s a) := by
    rcases CLe.total h c3 with h4 | h4
    · obtain ⟨e, he1, he2, -⟩ := fact2 (clt_app _ _) (CLe.refl _) h4
      obtain ⟨k, e0, hk, hk'⟩ := he1
      rw [rayN_Sb k hk] at hk'
      exact he2.conv hk'.symm
    · obtain ⟨e, he1, he2, -⟩ := fact2 (clt_app _ _) h4 (CLe.refl _)
      obtain ⟨k, e0, hk, hk'⟩ := he1
      rw [rayN_Sb k hk] at hk'
      exact he2.conv hk'.symm
  exact (heavy1 (heavy_up hX c1) hray.prec).trans_lt c2

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem remark_pair {a b z P Q Q' : STerm} (h1 : CLt z P) (h2 : CLe P (.app a z)) (h3 : CLt z Q')
    (h4 : CLe Q' Q) (h5 : CLe Q' (.app b z)) (hE : E P Q) :
    ∃ p' q', RayConv a p' ∧ RayConv b q' ∧ E p' q' := by

  obtain ⟨z0, P0, hz0, hP0, hzP⟩ := h1
  have h2' : CLe P0 (.app a z0) :=
    ((CLe.refl P).conv_left hP0.symm).trans (h2.conv_right (conv_appR hz0.symm))
  obtain ⟨r1, z1, p, hr1, hz1, hs1, hp⟩ := fact2_side hzP (.refl _) h2'

  obtain ⟨z0', Q0, hz0', hQ0, hzQ⟩ := h3
  have h5' : CLe Q0 (.app b z0') :=
    ((CLe.refl Q').conv_left hQ0.symm).trans (h5.conv_right (conv_appR hz0'.symm))
  obtain ⟨s1, z2, q, hs1', hz2, hs2, hq⟩ := fact2_side hzQ (.refl _) h5'

  obtain ⟨Q1, tQ, hQ1, htQ, hsQ⟩ := h4
  have hQs : Conv Q1 s1 := hQ1.trans (hQ0.symm.trans (conv_of_reflTransGen hs1'))
  obtain ⟨tQ', hsQ', htQ'⟩ := replace_suffix hsQ hQs
  have hzz : Conv z2 z1 := (conv_of_reflTransGen hz2).symm.trans
    (hz0'.trans (hz0.symm.trans (conv_of_reflTransGen hz1)))
  obtain ⟨tQ'', hsQ'', htQ''⟩ := replace_suffix (hs2.trans hsQ') (conv_appR (a := q) hzz)

  have hEr : E r1 tQ'' := (E_of_conv ((conv_of_reflTransGen hr1).symm.trans hP0)).trans'
    (hE.trans' (E_of_conv (htQ.symm.trans (htQ'.trans htQ''))))
  obtain ⟨ps, hrow, hps⟩ := E_run hEr
  obtain ⟨M1, hM1⟩ := initB_suffix hs1
  obtain ⟨M2, hM2⟩ := initB_suffix hsQ''
  rw [hM1, hM2] at hrow
  obtain ⟨res', hrow', hres⟩ := row_append (initB z1) hrow
  cases res' with
  | none => cases hres
  | some ps' =>
    simp only [Option.map_some, Option.some.injEq] at hres
    obtain ⟨p', q', hp', hq', hm⟩ := row_first_pair hrow' rfl rfl rfl
    have hE' : E p' q' := hps _ (by rw [hres]; exact List.mem_append_right _ hm)
    exact ⟨p', q', hp.trans hp', hq.trans hq', hE'⟩

theorem ray_le_app {g e : STerm} (h : RayConv g e) (y : STerm) : CLe (.app e y) (.app g y) := by
  obtain ⟨k, e0, hk, hc⟩ := h
  exact (rayN_app_le k hk y).conv_left (conv_appL hc)

theorem common_cut {d c z r : STerm} (hdc : CLe d c) (hzr : CLt z r) (h1 : CLe r (.app d z))
    (h2 : CLe r (.app c z)) : CLe (.app d z) (.app c z) := by
  obtain ⟨e, he1, he2, -⟩ := fact2 hzr h1 h2
  exact ray_le_app (ray_of_le hdc he1 he2) z

theorem ray_between {g h e : STerm} (hh : RayConv g h) (h1 : CLe h e) (h2 : CLe e g) : RayConv g e := by
  obtain ⟨k, h0, hk, hc⟩ := hh
  obtain ⟨j, u, -, hu, hue⟩ := ray_visits k hk (h1.conv_left hc.symm) h2
  exact ⟨j, u, hu, hue⟩

def NoLight (z t : STerm) : Prop := ∀ y, CLt z y → CLe y t → ¬ Light y

def LamW (W d c z : STerm) : Prop :=
  CLe d c ∧ CLe (.app c z) W ∧ Light z ∧ NoLight z (.app d z)

def InLam (W T : STerm) : Prop := CLe T W ∨ ∃ d c z, LamW W d c z ∧ CLe T (.app d z)

theorem lam_down {W T U : STerm} (hT : InLam W T) (hU : CLe U T) : InLam W U := by
  rcases hT with h | ⟨d, c, z, h1, h2⟩
  · exact Or.inl (hU.trans h)
  · exact Or.inr ⟨d, c, z, h1, hU.trans h2⟩

theorem lam_mono {W W' T : STerm} (hW : CLe W W') (hT : InLam W T) : InLam W' T := by
  rcases hT with h | ⟨d, c, z, ⟨a1, a2, a3, a4⟩, h2⟩
  · exact Or.inl (h.trans hW)
  · exact Or.inr ⟨d, c, z, ⟨a1, a2.trans hW, a3, a4⟩, h2⟩

theorem lam_cone {W T : STerm} (hT : InLam W T) : InCone W T := by
  rcases hT with h | ⟨d, c, z, ⟨a1, a2, -, -⟩, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨d, c, z, a1, a2, h2⟩

theorem NoLight.conv {z z' t t' : STerm} (h : NoLight z t) (hz : Conv z z') (ht : Conv t t') :
    NoLight z' t' := fun y h1 h2 => h y (h1.conv_left hz.symm) (h2.conv_right ht.symm)

theorem lam_trans {W T U : STerm} (hT : InLam W T) (hU : InLam T U) : InLam W U := by
  rcases hT with hTW | ⟨d, c, z, ⟨hdc, hcz, hzl, hnl⟩, hTd⟩
  · exact lam_mono hTW hU
  have hT' : InLam W T := Or.inr ⟨d, c, z, ⟨hdc, hcz, hzl, hnl⟩, hTd⟩
  rcases hU with hUT | ⟨e, g, y, ⟨heg, hgy, hyl, hnl'⟩, hUe⟩
  · exact lam_down hT' hUT
  have hyT : CLe y T := (clt_app g y).le.trans hgy
  have hyd : CLe y (.app d z) := hyT.trans hTd
  have hzW : CLe z W := (clt_app c z).le.trans hcz
  have hyz : CLe y z := by
    rcases CLe.total hyd (clt_app d z).le with h | h
    · exact h
    · by_cases hc : Conv z y
      · exact (CLe.refl z).conv_left hc
      · exact (hnl y (CLt_of_CLe_not_conv h hc) hyd hyl).elim
  rcases CLe.total (hgy.trans hTd) (clt_app d z).le with h | h
  · exact Or.inr ⟨e, g, y, ⟨heg, h.trans hzW, hyl, hnl'⟩, hUe⟩
  by_cases hyz' : Conv y z
  · obtain ⟨hh, hh1, hh2, -⟩ := fact2 (clt_app g y) (CLe.refl (.app g y))
      ((hgy.trans hTd).conv_right (conv_appR hyz'.symm))
    rcases CLe.total hh1.le heg with h3 | h3
    · exact lam_down hT' (hUe.trans ((ray_le_app (ray_between hh1 h3 heg) y).trans hgy))
    · refine Or.inr ⟨e, c, z, ⟨h3.trans (hh2.le.trans hdc), hcz, hzl, ?_⟩,
        hUe.conv_right (conv_appR hyz')⟩
      exact hnl'.conv hyz' (conv_appR hyz')
  · obtain ⟨k, hh, hk, hhz⟩ := fact1 (CLt_of_CLe_not_conv hyz hyz') h
    have hk' : RayConv g hh := ⟨k, hh, hk, .refl _⟩
    rcases CLe.total hk'.le heg with h3 | h3
    · exact lam_down hT' (hUe.trans ((ray_le_app (ray_between hk' h3 heg) y).trans hgy))
    · exact Or.inr ⟨e, hh, y, ⟨h3, hhz.trans hzW, hyl, hnl'⟩, hUe⟩

theorem lam_heavy {W T U : STerm} (hT : InLam W T) (hTW : ¬ CLe T W) (hUT : CLe U T)
    (hUW : CLe U W) : Light U := by
  by_contra hU
  rcases hT with h | ⟨d, c, z, ⟨hdc, hcz, hzl, -⟩, hTd⟩
  · exact hTW h
  have hUd : CLe U (.app d z) := hUT.trans hTd
  have hzU : CLt z U := by
    rcases CLe.total hUd (clt_app d z).le with h | h
    · exact (hU (light_down hzl h)).elim
    · by_cases hc : Conv z U
      · exact (hU (hzl.conv hc)).elim
      · exact CLt_of_CLe_not_conv h hc
  apply hTW
  refine hTd.trans (CLe.trans ?_ hcz)
  rcases CLe.total hUW hcz with h | h
  · exact common_cut hdc hzU hUd h
  · exact common_cut hdc (clt_app c z) (h.trans hUd) (CLe.refl _)

theorem LightL.warm {t : STerm} (h : LightL t) : RayConv t .s := by
  induction h with
  | s => exact RayConv.refl _
  | tw k _ ih =>
    obtain ⟨j, e, hj, hc⟩ := ih
    exact ⟨j + 1, e, ⟨_, ⟨_, heval_lit _ _⟩, hj⟩, hc⟩

theorem Light.not_cold {t : STerm} (h : Light t) : ¬ Cold t := by
  obtain ⟨t0, h1, h2⟩ := h
  rw [cold_iff, not_not]
  exact rayConv_conv h1.warm h2.symm

theorem lam_cold {a b X P Q : STerm} (ha : Cold a) (hab : InLam b a) (hnab : ¬ CLe a b)
    (h1 : CLt X P) (h2 : CLe P (.app a X)) (h3 : CLt X Q) (h4 : CLe Q (.app b X)) (hE : E P Q) :
    False := by
  obtain ⟨p, q, hp, hq, hpq⟩ := remark_pair h1 h2 h3 (CLe.refl Q) h4 hE
  have hc : Conv p q := cone (lam_cone (lam_down hab hp.le)) (Or.inl hq.le) hpq
  have hl : Light p := lam_heavy hab hnab hp.le (hq.le.conv_left hc.symm)
  apply hl.not_cold
  rw [cold_iff] at ha ⊢
  exact fun h => ha (hp.trans h)

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def AllE (Φ : STerm → STerm → Prop) (b t : STerm) : Prop :=
  ∀ g u, SufEq (.app g u) t → SufEq b u → Φ g u

structure EdgeP (Φ : STerm → STerm → Prop) : Prop where
  conv : ∀ {g u g' u'}, Φ g u → Conv g g' → Conv u u' → Φ g' u'
  split : ∀ {f z x y}, Φ f z → HEval f (.app (.app .s x) y) → Φ y z ∧ Φ (.app x z) (.app y z)

theorem sufEq_app_cases {v A B : STerm} (h : SufEq v (.app A B)) : v = .app A B ∨ SufEq v B := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr h.app_inv

theorem allE_step {Φ : STerm → STerm → Prop} (hP : EdgeP Φ) :
    ∀ {b t : STerm}, Above b t → AllE Φ b t → ∀ {t'}, Red t t' →
    ∃ b', (b' = b ∨ Red b b') ∧ Above b' t' ∧ AllE Φ b' t'
  | b, _, .one g, hA, t', r => by
    have h0 : Φ g b := hA g b (Or.inl rfl) (Or.inl rfl)
    cases r with
    | redex x y _ =>
      obtain ⟨s1, s2⟩ := hP.split h0 (heval_lit x y)
      refine ⟨b, Or.inl rfl, .more _ (.one _), fun g' u' h1 h2 => ?_⟩
      rcases sufEq_app_cases h1 with e | h1
      · injection e with e1 e2; subst e1 e2; exact s2
      rcases sufEq_app_cases h1 with e | h1
      · injection e with e1 e2; subst e1 e2; exact s1
      · exact ((Above.one g').not_both (h1.trans h2)).elim
    | @appL _ g' _ r =>
      refine ⟨b, Or.inl rfl, .one _, fun g'' u' h1 h2 => ?_⟩
      rcases sufEq_app_cases h1 with e | h1
      · injection e with e1 e2; subst e1 e2; exact hP.conv h0 (.step r) (.refl _)
      · exact ((Above.one g'').not_both (h1.trans h2)).elim
    | @appR _ _ b'' r =>
      refine ⟨b'', Or.inr r, .one _, fun g' u' h1 h2 => ?_⟩
      rcases sufEq_app_cases h1 with e | h1
      · injection e with e1 e2; subst e1 e2; exact hP.conv h0 (.refl _) (.step r)
      · exact ((Above.one g').not_both (h1.trans h2)).elim
  | b, _, .more g hs, hA, t', r => by
    rename_i s0
    have h0 : Φ g s0 := hA g s0 (Or.inl rfl) (Or.inr hs)
    have hAs : AllE Φ b s0 := fun g' u' h1 h2 => hA g' u' (Or.inr (h1.app g)) h2
    cases r with
    | redex x y _ =>
      obtain ⟨s1, s2⟩ := hP.split h0 (heval_lit x y)
      refine ⟨b, Or.inl rfl, .more _ (.more _ hs), fun g' u' h1 h2 => ?_⟩
      rcases sufEq_app_cases h1 with e | h1
      · injection e with e1 e2; subst e1 e2; exact s2
      rcases sufEq_app_cases h1 with e | h1
      · injection e with e1 e2; subst e1 e2; exact s1
      · exact hAs g' u' h1 h2
    | @appL _ g' _ r =>
      refine ⟨b, Or.inl rfl, .more _ hs, fun g'' u' h1 h2 => ?_⟩
      rcases sufEq_app_cases h1 with e | h1
      · injection e with e1 e2; subst e1 e2; exact hP.conv h0 (.step r) (.refl _)
      · exact hAs g'' u' h1 h2
    | @appR _ _ s1 r =>
      obtain ⟨b', hb', hab', hA'⟩ := allE_step hP hs hAs r
      refine ⟨b', hb', .more _ hab', fun g' u' h1 h2 => ?_⟩
      rcases sufEq_app_cases h1 with e | h1
      · injection e with e1 e2; subst e1 e2; exact hP.conv h0 (.refl _) (.step r)
      · exact hA' g' u' h1 h2

theorem allE_star {Φ : STerm → STerm → Prop} (hP : EdgeP Φ) {b t c : STerm} (hb : Above b t)
    (hA : AllE Φ b t) (r : RedStar t c) : ∃ b', RedStar b b' ∧ Above b' c ∧ AllE Φ b' c := by
  induction r with
  | refl => exact ⟨b, .refl, hb, hA⟩
  | tail _ r ih =>
    obtain ⟨b1, h1, h2, h3⟩ := ih
    obtain ⟨b2, h4, h5, h6⟩ := allE_step hP h2 h3 r
    refine ⟨b2, ?_, h5, h6⟩
    rcases h4 with rfl | h4
    · exact h1
    · exact h1.tail h4

theorem AllE.sub {Φ : STerm → STerm → Prop} {b t c : STerm} (h : AllE Φ b c) (hs : SufEq t c) :
    AllE Φ b t := fun g u h1 h2 => h g u (h1.trans hs) h2

theorem expose_inv {Φ : STerm → STerm → Prop} (hP : EdgeP Φ) {b t T : STerm} (hb : Above b t)
    (hA : AllE Φ b t) (hT : CLe T t) (hbT : CLt b T) :
    ∃ b' T', Conv b' b ∧ Conv T' T ∧ Above b' T' ∧ AllE Φ b' T' := by
  obtain ⟨T0, t0, hT0, ht0, hs⟩ := hT
  obtain ⟨c, h1, h2⟩ := conv_iff_join.1 ht0
  obtain ⟨T1, hT1, hs1⟩ := down_red_star' hs h1
  obtain ⟨b', hb1, hb2, hb3⟩ := allE_star hP hb hA h2
  have hbb : Conv b' b := (conv_of_reflTransGen hb1).symm
  have hTT : Conv T1 T := (conv_of_reflTransGen hT1).symm.trans hT0
  refine ⟨b', T1, hbb, hTT, ?_, hb3.sub hs1⟩
  rcases sufEq_total (Or.inr hb2) hs1 with h | h
  · rcases h with e | h
    · subst e
      exact (CLt.irrefl _ (hbT.trans_le ((CLe.refl b').conv_left hTT |>.conv_right hbb))).elim
    · exact h
  · exact (CLt.irrefl _ (hbT.trans_le (h.cle.conv_left hTT |>.conv_right hbb))).elim

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def SplitC (Φ : STerm → STerm → Prop) : Prop :=
  ∀ {f z x y}, Φ f z → HEval f (.app (.app .s x) y) → Φ y z ∧ Φ (.app x z) (.app y z)

theorem mem_initB : ∀ {t : STerm} {e : Edge}, e ∈ initB t → SufEq (.app e.1 e.2) t
  | .s, e, h => by simp [initB, init] at h
  | .app f Y, e, h => by
    rw [initB_app] at h
    rcases List.mem_append.1 h with h | h
    · exact Or.inr ((mem_initB h).app f)
    · simp only [List.mem_singleton] at h
      subst h; exact Or.inl rfl

theorem row_first_inv {Φ Ψ : STerm → STerm → Prop} (sΦ : SplitC Φ) (sΨ : SplitC Ψ)
    {B1 B2 : List Edge} {ps : List (STerm × STerm)}
    (h : RowR B1 B2 (some ps)) (c1 : CB B1) (c2 : CB B2) (hb : BotR Conv B1 B2)
    (hX : ∀ e ∈ B1, Φ e.1 e.2) (hY : ∀ e ∈ B2, Ψ e.1 e.2) (hne : ¬ Conv (topV B1) (topV B2)) :
    ∃ f g z w, (f, g) ∈ ps ∧ ¬ Conv f g ∧ Conv z w ∧ BT f g ∧
      CLe (.app f z) (topV B1) ∧ CLe (.app g w) (topV B2) ∧ Φ f z ∧ Ψ g w := by
  generalize hres : some ps = res at h
  induction h generalizing ps with
  | nil => exact absurd (.refl _) hne
  | nilL => cases hres
  | nilR => cases hres
  | type _ => cases hres
  | bad _ _ _ => cases hres
  | @ok f z g w L1 L2 res _ hfg _ hrow ih =>
    cases res with
    | none => cases hres
    | some ps' =>
      simp only [Option.map_some, Option.some.injEq] at hres
      subst hres
      have hzw : Conv z w := hb
      by_cases hc : Conv f g
      · have hn := rowR_nil_iff hrow
        by_cases h1 : L1 = []
        · exfalso
          apply hne
          rw [topV_cons, topV_cons, ite_t h1, ite_t (hn.1 h1)]
          exact conv_app hc hzw
        · have hL2 : L2 ≠ [] := fun h' => h1 (hn.2 h')
          have e1 : topV ((f, z) :: L1) = topV L1 := by rw [topV_cons, ite_f h1]
          have e2 : topV ((g, w) :: L2) = topV L2 := by rw [topV_cons, ite_f hL2]
          rw [e1, e2] at hne ⊢
          obtain ⟨f', g', z', w', hm, h2, h3, h4, h5, h6, h7, h8⟩ :=
            ih (CB_tail c1) (CB_tail c2) (botR_next cong_conv c1 c2 hc hzw)
              (fun e he => hX e (List.mem_cons_of_mem _ he))
              (fun e he => hY e (List.mem_cons_of_mem _ he)) hne rfl
          exact ⟨f', g', z', w', List.mem_cons_of_mem _ hm, h2, h3, h4, h5, h6, h7, h8⟩
      · exact ⟨f, g, z, w, List.mem_cons_self, hc, hzw, hfg, cut_of_mem c1 _ List.mem_cons_self,
          cut_of_mem c2 _ List.mem_cons_self, hX _ List.mem_cons_self, hY _ List.mem_cons_self⟩
  | @splitL f z g w x y L1 L2 res _ _ _ hf _ ih =>
    subst hres
    have hne' : ¬ Conv (topV ((y, z) :: (.app x z, .app y z) :: L1)) (topV ((g, w) :: L2)) :=
      fun h' => hne ((topV_split hf).symm.trans h')
    have hX' : ∀ e ∈ (y, z) :: (.app x z, .app y z) :: L1, Φ e.1 e.2 := by
      intro e he
      obtain ⟨s1, s2⟩ := sΦ (hX _ List.mem_cons_self) hf
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact s1
      · exact s2
      · exact hX e (List.mem_cons_of_mem _ he)
    obtain ⟨f', g', z', w', hm, h2, h3, h4, h5, h6, h7, h8⟩ := ih (CB_splitL hf c1) c2 hb hX' hY hne' rfl
    exact ⟨f', g', z', w', hm, h2, h3, h4, h5.conv_right (topV_split hf), h6, h7, h8⟩
  | stuckL _ _ _ _ => cases hres
  | @splitR f z g w a b L1 L2 res _ _ _ hg _ ih =>
    subst hres
    have hne' : ¬ Conv (topV ((f, z) :: L1)) (topV ((b, w) :: (.app a w, .app b w) :: L2)) :=
      fun h' => hne (h'.trans (topV_split hg))
    have hY' : ∀ e ∈ (b, w) :: (.app a w, .app b w) :: L2, Ψ e.1 e.2 := by
      intro e he
      obtain ⟨s1, s2⟩ := sΨ (hY _ List.mem_cons_self) hg
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact s1
      · exact s2
      · exact hY e (List.mem_cons_of_mem _ he)
    obtain ⟨f', g', z', w', hm, h2, h3, h4, h5, h6, h7, h8⟩ := ih c1 (CB_splitL hg c2) hb hX hY' hne' rfl
    exact ⟨f', g', z', w', hm, h2, h3, h4, h5, h6.conv_right (topV_split hg), h7, h8⟩
  | stuckR _ _ _ _ => cases hres

theorem clash_inv {Φ Ψ : STerm → STerm → Prop} (sΦ : SplitC Φ) (sΨ : SplitC Ψ) {x p q : STerm}
    (hp : Above x p) (hq : Above x q) (hΦ : AllE Φ x p) (hΨ : AllE Ψ x q) (hE : E p q)
    (hne : ¬ Conv p q) :
    ∃ L L' W W', E L L' ∧ ¬ Conv L L' ∧ Conv W W' ∧ BT L L' ∧
      CLe (.app L W) p ∧ CLe (.app L' W') q ∧ Φ L W ∧ Ψ L' W' ∧ CLe x W := by
  obtain ⟨f, M1, hM1, hb1⟩ := initB_above'' hp
  obtain ⟨g, M2, hM2, hb2⟩ := initB_above'' hq
  obtain ⟨ps, hrow, hps⟩ := E_run hE
  rw [hM1, hM2] at hrow
  obtain ⟨res', hrow', hres⟩ := row_append (initB x) hrow
  cases res' with
  | none => cases hres
  | some ps' =>
    simp only [Option.map_some, Option.some.injEq] at hres
    have c1 : CB ((f, x) :: M1) := by
      have := CB_initB p; rw [hM1] at this; exact CB_append_right _ this
    have c2 : CB ((g, x) :: M2) := by
      have := CB_initB q; rw [hM2] at this; exact CB_append_right _ this
    have t1 : topV ((f, x) :: M1) = p := by
      rw [← topV_append (initB x) (List.cons_ne_nil _ _), ← hM1, topV_initB]
    have t2 : topV ((g, x) :: M2) = q := by
      rw [← topV_append (initB x) (List.cons_ne_nil _ _), ← hM2, topV_initB]
    have m1 : ∀ e ∈ (f, x) :: M1, e ∈ initB p := fun e he => by
      rw [hM1]; exact List.mem_append_right _ he
    have m2 : ∀ e ∈ (g, x) :: M2, e ∈ initB q := fun e he => by
      rw [hM2]; exact List.mem_append_right _ he
    have hX : ∀ e ∈ (f, x) :: M1, (fun g u => Φ g u ∧ CLe x u) e.1 e.2 :=
      fun e he => ⟨hΦ _ _ (mem_initB (m1 e he)) (hb1 e he), (hb1 e he).cle⟩
    have hY : ∀ e ∈ (g, x) :: M2, Ψ e.1 e.2 :=
      fun e he => hΨ _ _ (mem_initB (m2 e he)) (hb2 e he)
    have sΦ' : SplitC (fun g u => Φ g u ∧ CLe x u) := fun h hf =>
      ⟨⟨(sΦ h.1 hf).1, h.2⟩, ⟨(sΦ h.1 hf).2, h.2.trans (clt_app _ _).le⟩⟩
    obtain ⟨f', g', z, w, hm, h2, h3, h4, h5, h6, ⟨h7, h9⟩, h8⟩ :=
      row_first_inv (Φ := fun g u => Φ g u ∧ CLe x u) (Ψ := Ψ) sΦ' sΨ hrow' c1 c2 (Conv.refl x) hX hY (by rw [t1, t2]; exact hne)
    rw [t1] at h5
    rw [t2] at h6
    exact ⟨f', g', z, w, hps _ (by rw [hres]; exact List.mem_append_right _ hm), h2, h3, h4,
      h5, h6, h7, h8, h9⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem mvs_conv {f f' p : STerm} (hc : Conv f f') (h : ReflTransGen Mv f p) :
    ∃ p', ReflTransGen Mv f' p' ∧ Conv p' p := by
  rcases h.cases_head with rfl | ⟨q, h1, h2⟩
  · exact ⟨f', .refl, hc.symm⟩
  · exact ⟨p, .head (mv_conv hc h1) h2, .refl _⟩

theorem prec_conv {p f f' : STerm} (h : Prec p f) (hc : Conv f f') : Prec p f' := by
  obtain ⟨p0, h1, h2⟩ := h
  obtain ⟨p1, h3, h4⟩ := mvs_conv hc h1
  exact ⟨p1, h3, h4.trans h2⟩

theorem Prec.conv_left {p p' f : STerm} (h : Prec p f) (hc : Conv p p') : Prec p' f := by
  obtain ⟨p0, h1, h2⟩ := h
  exact ⟨p0, h1, h2.trans hc⟩

theorem Prec.refl' {p f : STerm} (hc : Conv f p) : Prec p f := ⟨f, .refl, hc⟩

theorem Prec.trans {p q r : STerm} (h1 : Prec p q) (h2 : Prec q r) : Prec p r := by
  obtain ⟨q0, h3, h4⟩ := h2
  obtain ⟨p0, h5, h6⟩ := prec_conv h1 h4.symm
  exact ⟨p0, h3.trans h5, h6⟩

theorem Prec.mv {p q r : STerm} (h1 : Mv q p) (h2 : Prec q r) : Prec p r :=
  Prec.trans ⟨p, .single h1, .refl _⟩ h2

theorem mv_snd {f a b : STerm} (h : HEval f (.app (.app .s a) b)) : Mv f b := ⟨a, b, h, Or.inl (.refl _)⟩

theorem mv_fst {f a b : STerm} (h : HEval f (.app (.app .s a) b)) (hab : CLe a b) : Mv f a :=
  ⟨a, b, h, Or.inr ⟨.refl _, hab⟩⟩

theorem prec_head {f a b F : STerm} (hF : Prec f F) (h : HEval f (.app (.app .s a) b)) :
    Prec (.app (.app .s a) b) F :=
  hF.conv_left (conv_of_reflTransGen h.redStar)

inductive Hist (X f : STerm) : STerm → STerm → Prop
  | nil : Hist X f X f
  | step {Z F A B : STerm} : Hist X f Z F → Prec (.app (.app .s A) B) F →
      Hist X f (.app B Z) (.app A Z)

def Orig (X f L W : STerm) : Prop := ∃ Z F, Hist X f Z F ∧ Prec L F ∧ Conv Z W

def InM (X f T : STerm) : Prop := ∃ Z F L, Hist X f Z F ∧ Prec L F ∧ CLe X T ∧ CLe T (.app L Z)

theorem orig_edgeP (X f : STerm) : EdgeP (Orig X f) where
  conv := fun ⟨Z, F, h1, h2, h3⟩ hg hu => ⟨Z, F, h1, h2.conv_left hg, h3.trans hu⟩
  split := fun ⟨Z, F, h1, h2, h3⟩ hL =>
    ⟨⟨Z, F, h1, Prec.mv (mv_snd hL) h2, h3⟩,
     ⟨_, _, .step h1 (prec_head h2 hL), Prec.refl' (conv_appR h3), conv_appR h3⟩⟩

theorem orig_splitC (X f : STerm) : SplitC (Orig X f) := (orig_edgeP X f).split

theorem Hist.real {X f Z F : STerm} (h : Hist X f Z F) : SufEq X Z ∧ AllE (Orig X f) X Z := by
  induction h with
  | nil => exact ⟨Or.inl rfl, fun g u h1 h2 => ((Above.one g).not_both (h1.trans h2)).elim⟩
  | @step Z F A B hh hp ih =>
    refine ⟨Or.inr (ih.1.app B), fun g u h1 h2 => ?_⟩
    rcases sufEq_app_cases h1 with e | h1
    · injection e with e1 e2
      subst e1 e2
      exact ⟨_, _, hh, Prec.mv (mv_snd (heval_lit _ _)) hp, .refl _⟩
    · exact ih.2 g u h1 h2

theorem Hist.le {X f Z F : STerm} (h : Hist X f Z F) : CLe X Z := h.real.1.cle

theorem origin_path {X f T : STerm} (hT : InM X f T) (hXT : CLt X T) :
    ∃ x t, Conv x X ∧ Conv t T ∧ Above x t ∧ AllE (Orig X f) x t := by
  obtain ⟨Z, F, L, hh, hL, -, hTL⟩ := hT
  obtain ⟨h1, h2⟩ := hh.real
  have hA : AllE (Orig X f) X (.app L Z) := fun g u h3 h4 => by
    rcases sufEq_app_cases h3 with e | h3
    · injection e with e1 e2
      subst e1 e2
      exact ⟨_, _, hh, hL, .refl _⟩
    · exact h2 g u h3 h4
  exact expose_inv (orig_edgeP X f) (h1.app L) hA hTL hXT

theorem replace_allE {Φ : STerm → STerm → Prop} (hP : EdgeP Φ) {x t x' : STerm} (h : Above x t)
    (hA : AllE Φ x t) (hc : Conv x x') : ∃ t', Above x' t' ∧ Conv t t' ∧ AllE Φ x' t' := by
  induction h with
  | one g =>
    refine ⟨_, .one g, conv_appR hc, fun g' u h1 h2 => ?_⟩
    rcases sufEq_app_cases h1 with e | h1
    · injection e with e1 e2
      subst e1 e2
      exact hP.conv (hA _ x (Or.inl rfl) (Or.inl rfl)) (.refl _) hc
    · exact ((Above.one g').not_both (h1.trans h2)).elim
  | @more g s0 hs ih =>
    obtain ⟨s', h1, h2, h3⟩ := ih (fun g' u h4 h5 => hA g' u (Or.inr (h4.app g)) h5)
    refine ⟨_, .more g h1, conv_appR h2, fun g' u h4 h5 => ?_⟩
    rcases sufEq_app_cases h4 with e | h4
    · injection e with e1 e2
      subst e1 e2
      exact hP.conv (hA _ s0 (Or.inl rfl) (Or.inr hs)) (.refl _) h2
    · exact h3 g' u h4 h5

theorem clash_M {X f g P Q : STerm} (hP : InM X f P) (hQ : InM X g Q) (hXP : CLt X P)
    (hXQ : CLt X Q) (hE : E P Q) (hne : ¬ Conv P Q) :
    ∃ L L' W W', E L L' ∧ ¬ Conv L L' ∧ Conv W W' ∧ BT L L' ∧ CLe (.app L W) P ∧
      CLe (.app L' W') Q ∧ Orig X f L W ∧ Orig X g L' W' ∧ CLe X W := by
  obtain ⟨x1, p1, hx1, hp1, ha1, hA1⟩ := origin_path hP hXP
  obtain ⟨x2, q1, hx2, hq1, ha2, hA2⟩ := origin_path hQ hXQ
  obtain ⟨q2, hb2, hq2, hA2'⟩ := replace_allE (orig_edgeP X g) ha2 hA2 (hx2.trans hx1.symm)
  have hE' : E p1 q2 := (E_of_conv hp1).trans' (hE.trans' (E_of_conv (hq1.symm.trans hq2)))
  have hne' : ¬ Conv p1 q2 := fun h => hne (hp1.symm.trans (h.trans (hq2.symm.trans hq1)))
  obtain ⟨L, L', W, W', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    clash_inv (orig_splitC X f) (orig_splitC X g) ha1 hb2 hA1 hA2' hE' hne'
  exact ⟨L, L', W, W', h1, h2, h3, h4, h5.conv_right hp1, h6.conv_right (hq2.symm.trans hq1),
    h7, h8, h9.conv_left hx1⟩

theorem origin_ord {X f : STerm} (hX : Heavy X) {Z F : STerm} (hh : Hist X f Z F) :
    ∀ {L a b : STerm}, Prec L F → CLe (.app (.app .s a) b) (.app L Z) → CLt X b → CLt a b := by
  induction hh with
  | nil => exact fun _ h1 h2 => heavy2 hX h1 h2
  | @step Z F A B hh hp ih =>
    intro L a b hL h1 h2
    have hZ : Heavy (.app B Z) := heavy_up hX (hh.le.trans (clt_app _ _).le)
    have hbL : CLe b (.app L (.app B Z)) := (clt_app _ _).le.trans h1
    by_cases hc : Conv b (.app B Z)
    ·
      have h1' : CLe (.app (.app .s a) (.app B Z)) (.app L (.app B Z)) :=
        (h1.conv_left (conv_appR hc))
      have hray : RayConv L (.app .s a) := by
        obtain ⟨e, he1, he2, -⟩ := fact2 (clt_app _ _) (CLe.refl _) h1'
        obtain ⟨k, e0, hk, hk'⟩ := he1
        rw [rayN_Sb k hk] at hk'
        exact he2.conv hk'.symm
      have h5 : CLe a Z := heavy1 (heavy_up hX hh.le) (hray.prec.trans hL)
      exact (h5.trans_lt (clt_app B Z)).conv_right hc.symm
    rcases CLe.total hbL (clt_app L (.app B Z)).le with h3 | h3
    ·
      have h4 : CLt b (.app B Z) := CLt_of_CLe_not_conv h3 hc
      have h5 : CLe (.app (.app .s a) b) (.app B Z) := by
        rcases CLe.total h1 (clt_app L (.app B Z)).le with h6 | h6
        · exact h6
        · exact (CLe.refl (.app (.app .s a) b)).conv_right (imm_succ (heval_lit a b) h4 h6).symm
      exact ih (Prec.mv (mv_snd (heval_lit A B)) hp) h5 h2
    · exact heavy2 hZ h1 (CLt_of_CLe_not_conv h3 (fun h => hc h.symm))

theorem origin_last {X f V F0 A B L : STerm} (hh : Hist X f V F0)
    (hp : Prec (.app (.app .s A) B) F0) (hAB : CLe A B) (hL : Prec L (.app A V)) :
    InCone (.app B V) L ∧ (CLe X L → InM X f L) := by
  refine ⟨Or.inr ⟨A, B, V, hAB, CLe.refl _, prec_le hL⟩, fun hXL => ?_⟩
  exact ⟨V, F0, A, hh, Prec.mv (mv_fst (heval_lit A B) hAB) hp, hXL, prec_le hL⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem Hist.cases' {X f Z F : STerm} (h : Hist X f Z F) :
    (Z = X ∧ F = f) ∨ ∃ Z0 F0 A B, Hist X f Z0 F0 ∧ Prec (.app (.app .s A) B) F0 ∧
      Z = .app B Z0 ∧ F = .app A Z0 := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | step h1 h2 => exact Or.inr ⟨_, _, _, _, h1, h2, rfl, rfl⟩

theorem ray_Sa {L a z : STerm} (h : CLe (.app (.app .s a) z) (.app L z)) : RayConv L (.app .s a) := by
  obtain ⟨e, he1, he2, -⟩ := fact2 (clt_app _ _) (CLe.refl _) h
  obtain ⟨k, e0, hk, hk'⟩ := he1
  rw [rayN_Sb k hk] at hk'
  exact he2.conv hk'.symm

theorem adj {a b Y T : STerm} (h1 : CLe (.app (.app .s a) b) T) (h2 : CLe Y T) (h3 : CLt b Y) :
    CLe (.app (.app .s a) b) Y := by
  rcases CLe.total h1 h2 with h | h
  · exact h
  · exact (CLe.refl (.app (.app .s a) b)).conv_right (imm_succ (heval_lit a b) h3 h).symm

theorem tail_step {X f Z F A' B' A B : STerm} (hX : Heavy X) (hh : Hist X f Z F)
    (hp' : Prec (.app (.app .s A') B') F) (hp : Prec (.app (.app .s A) B) (.app A' Z))
    (hun : ¬ CLe A B) :
    (CLe B X ∧ (CLt B X → CLe (.app (.app .s A) B) X)) ∨
      (Conv B Z ∧ CLt X Z ∧ ¬ CLe A' B') := by
  have hXZ : CLe X Z := hh.le
  have hZ : Heavy Z := heavy_up hX hXZ
  have hle := prec_le hp
  have hB : CLe B (.app A' Z) := (clt_app _ _).le.trans hle

  have hBZ : CLe B Z := by
    rcases CLe.total hB (clt_app A' Z).le with h | h
    · exact h
    · by_cases hc : Conv Z B
      · exact (CLe.refl Z).conv_left hc
      · exact (hun (heavy2 hZ hle (CLt_of_CLe_not_conv h hc)).le).elim
  have hXB : CLe X B ∨ CLe B X := CLe.total hXZ hBZ
  by_cases hBX : CLe B X
  · refine Or.inl ⟨hBX, fun hlt => adj hle (hXZ.trans (clt_app _ _).le) hlt⟩
  have hXB' : CLt X B := by
    rcases hXB with h | h
    · exact CLt_of_CLe_not_conv h (fun hc => hBX ((CLe.refl X).conv_left hc))
    · exact (hBX h).elim
  by_cases hc : Conv B Z
  · refine Or.inr ⟨hc, hXB'.trans_le hBZ, fun hord => ?_⟩

    have hray : RayConv A' (.app .s A) := ray_Sa (hle.conv_left (conv_appR hc))
    have hpA : Prec (.app .s A) F := hray.prec.trans (Prec.mv (mv_fst (heval_lit A' B') hord) hp')
    rcases hh.cases' with ⟨rfl, -⟩ | ⟨Z0, F0, A'', B'', hh0, -, rfl, rfl⟩
    · exact hBX ((CLe.refl _).conv_left hc.symm)
    · have h1 : CLe A Z0 := heavy1 (heavy_up hX hh0.le) hpA
      exact hun ((h1.trans_lt (clt_app B'' Z0)).le.conv_right hc.symm)
  ·
    have hBZ' : CLt B Z := CLt_of_CLe_not_conv hBZ hc
    have h1 : CLe (.app (.app .s A) B) Z := adj hle (clt_app _ _).le hBZ'
    rcases hh.cases' with ⟨rfl, -⟩ | ⟨Z0, F0, A'', B'', hh0, hp0, rfl, rfl⟩
    · exact (hBX hBZ).elim
    · exact (hun (origin_ord hX hh0 (Prec.mv (mv_snd (heval_lit A'' B'')) hp0) h1 hXB').le).elim

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem ray_last {q u : STerm} (h : RayConv q u) (hn : ¬ Conv q u) :
    ∃ t c y, RayConv q t ∧ HEval t (.app (.app .s c) y) ∧ Conv y u := by
  obtain ⟨k, u0, hk, hc⟩ := h
  rcases k with _ | k
  · have e : q = u0 := hk
    subst e
    exact (hn hc).elim
  · obtain ⟨t, h1, h2⟩ := RayN.split (k := k) (l := 1) hk
    obtain ⟨y, ⟨c, hy⟩, h3⟩ := h2
    have e : y = u0 := h3
    subst e
    exact ⟨t, c, y, ⟨k, t, h1, .refl _⟩, hy, hc⟩

structure USeq (U : ℕ → STerm) (l : ℕ) : Prop where
  rc : ∀ j, 1 ≤ j → j < l → Conv (U (j + 1)) (.app (U (j - 1)) (U j))
  first : CLt (U 0) (U 1)

theorem USeq.step {U : ℕ → STerm} {l : ℕ} (hU : USeq U l) {j : ℕ} (hj : j < l) :
    CLt (U j) (U (j + 1)) := by
  rcases j with _ | j
  · exact hU.first
  · exact (clt_app _ _).trans_le ((CLe.refl _).conv_right (hU.rc (j + 1) (by omega) hj).symm)

theorem USeq.mono {U : ℕ → STerm} {l : ℕ} (hU : USeq U l) :
    ∀ n {a}, a + n ≤ l → CLe (U a) (U (a + n))
  | 0, a, _ => CLe.refl _
  | n + 1, a, h => (hU.mono n (by omega)).trans (hU.step (j := a + n) (by omega)).le

theorem USeq.le {U : ℕ → STerm} {l : ℕ} (hU : USeq U l) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ l) :
    CLe (U a) (U b) := by
  have := hU.mono (b - a) (a := a) (by omega)
  rwa [Nat.add_sub_cancel' hab] at this

theorem sync_push {U : ℕ → STerm} {l : ℕ} (hU : USeq U l) :
    ∀ n i q, l = i + 1 + n → 1 ≤ i → CLt (U (i - 1)) q → CLe (.app q (U i)) (U l) → False := by
  intro n
  induction n with
  | zero =>
    intro i q hl hi hq hql
    exact go hU i q (by omega) hi hq hql fun c hc => by
      subst hl
      exact CLt.irrefl _ ((clt_app _ _).trans_le hc)
  | succ n ih =>
    intro i q hl hi hq hql
    exact go hU i q (by omega) hi hq hql fun c hc => ih (i + 1) _ (by omega) (by omega)
      (by simpa using clt_app c (U i)) hc
where
  go {U : ℕ → STerm} {l : ℕ} (hU : USeq U l) (i : ℕ) (q : STerm) (hil : i < l) (hi : 1 ≤ i)
      (hq : CLt (U (i - 1)) q) (hql : CLe (.app q (U i)) (U l))
      (k : ∀ c, CLe (.app (.app c (U i)) (U (i + 1))) (U l) → False) : False := by
    have hrec := hU.rc i hi hil
    have h1 : CLe (.app (U (i - 1)) (U i)) (U l) :=
      ((CLe.refl _).conv_left hrec).trans (hU.le (by omega) le_rfl)
    obtain ⟨e, he1, he2⟩ : ∃ e, RayConv q e ∧ RayConv (U (i - 1)) e := by
      rcases CLe.total hql h1 with h | h
      · obtain ⟨e, a, b, -⟩ := fact2 (clt_app _ _) (CLe.refl _) h
        exact ⟨e, a, b⟩
      · obtain ⟨e, a, b, -⟩ := fact2 (clt_app _ _) h (CLe.refl _)
        exact ⟨e, a, b⟩
    have hray : RayConv q (U (i - 1)) := ray_of_le hq.le he2 he1
    obtain ⟨t, c, y, ht, hty, hy⟩ := ray_last hray (fun hc => CLt.irrefl _ (hq.trans_le
      ((CLe.refl q).conv_right hc)))
    apply k c
    have h2 : Conv (.app t (U i)) (.app (.app c (U i)) (U (i + 1))) :=
      (conv_appL (conv_of_reflTransGen hty.redStar)).trans ((Conv.step (.redex _ _ _)).trans
        (conv_appR ((conv_appL hy).trans hrec.symm)))
    exact ((CLe.refl _).conv_left h2).trans ((ray_le_app ht (U i)).trans hql)

theorem no_jump {U : ℕ → STerm} {l : ℕ} (hU : USeq U l) {z H : STerm} {j : ℕ} (hB : CLe (U 0) z)
    (hj1 : 1 ≤ j) (hjl : j < l) (hz : CLt z (U j)) (hH : CLt (U j) (.app H z))
    (hHl : CLe (.app H z) (U l)) : False := by
  classical
  have hex : ∃ m, CLt z (U m) := ⟨j, hz⟩
  let m := Nat.find hex
  have hm : CLt z (U m) := Nat.find_spec hex
  have hmj : m ≤ j := Nat.find_min' hex hz
  have hm0 : m ≠ 0 := fun h0 => by
    have : CLt z (U 0) := h0 ▸ hm
    exact CLt.irrefl _ (this.trans_le hB)
  have hzl : CLe z (U l) := hz.le.trans (hU.le (by omega) (by omega))
  have hprev : CLe (U (m - 1)) z := by
    rcases CLe.total (hU.le (a := m - 1) (b := l) (by omega) le_rfl) hzl with h | h
    · exact h
    · by_cases hc : Conv z (U (m - 1))
      · exact (CLe.refl z).conv_left hc
      · exact absurd (CLt_of_CLe_not_conv h hc) (Nat.find_min hex (by omega))
  have hmH : CLt (U m) (.app H z) := (hU.le hmj (by omega)).trans_lt hH
  obtain ⟨d, v, c1, c2, c3⟩ := fact1b hm hmH
  exact sync_push hU (l - m - 1) m (.app d v) (by omega) (by omega)
    ((hprev.trans c1).trans_lt (clt_app d v)) (c3.trans hHl)

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem ray_strict {D u z : STerm} (h : RayConv D u) (hn : ¬ Conv D u) :
    CLt (.app u z) (.app D z) := by
  obtain ⟨t, c, y, ht, hty, hy⟩ := ray_last h hn
  have h2 : Conv (.app t z) (.app (.app c z) (.app y z)) :=
    (conv_appL (conv_of_reflTransGen hty.redStar)).trans (Conv.step (.redex _ _ _))
  exact ((clt_app _ _).conv_left (conv_appL hy)).trans_le
    (((CLe.refl _).conv_left h2).trans (ray_le_app ht z))

theorem next_le {U : ℕ → STerm} {l : ℕ} (hU : USeq U l) {j : ℕ} (hj : 1 ≤ j) (hjl : j < l)
    {z H : STerm} (h0 : CLe (U 0) z) (hz : CLt z (U (j + 1))) (hHl : CLe (.app H z) (U l)) :
    CLe (.app H z) (U (j + 1)) := by
  by_cases hjl' : j + 1 = l
  · subst hjl'; exact hHl
  rcases CLe.total hHl (hU.le (a := j + 1) (b := l) (by omega) le_rfl) with h | h
  · exact h
  · by_cases hc : Conv (U (j + 1)) (.app H z)
    · exact (CLe.refl _).conv_left hc
    · exact (no_jump hU h0 (by omega) (by omega) hz (CLt_of_CLe_not_conv h hc) hHl).elim

theorem trap {U : ℕ → STerm} {l : ℕ} (hU : USeq U l) {j : ℕ} (hj : 1 ≤ j) (hjl : j < l)
    {V P : STerm} (h0 : CLe (U 0) V) (hVP : CLe (.app P V) (U (j + 1))) {Z F : STerm}
    (hh : Hist V P Z F) (hZl : CLe Z (U l)) : CLe (.app F Z) (U (j + 1)) := by
  induction hh with
  | nil => exact hVP
  | @step Z F C D hh hp ih =>
    have hZ' : CLe Z (U l) := (clt_app D Z).le.trans hZl
    have hFZ := ih hZ'
    have hz : CLt Z (U (j + 1)) := (clt_app F Z).trans_le hFZ
    have hD : CLe (.app D Z) (U (j + 1)) := next_le hU hj hjl (h0.trans hh.le) hz hZl
    have hDF : CLe D F := (clt_app _ _).le.trans (prec_le hp)
    obtain ⟨e, he1, he2⟩ : ∃ e, RayConv F e ∧ RayConv D e := by
      rcases CLe.total hFZ hD with h | h
      · obtain ⟨e, a, b, -⟩ := fact2 (clt_app _ _) (CLe.refl _) h
        exact ⟨e, a, b⟩
      · obtain ⟨e, a, b, -⟩ := fact2 (clt_app _ _) h (CLe.refl _)
        exact ⟨e, a, b⟩
    have hray : RayConv F (.app (.app .s C) D) :=
      ray_between (ray_of_le hDF he2 he1) (clt_app _ _).le (prec_le hp)
    have h3 : Conv (.app (.app (.app .s C) D) Z) (.app (.app C Z) (.app D Z)) := .step (.redex _ _ _)
    exact ((CLe.refl _).conv_left h3).trans ((ray_le_app hray Z).trans hFZ)

theorem select {U : ℕ → STerm} {l : ℕ} (hU : USeq U l) {j : ℕ} (hj : 1 ≤ j) (hjl : j < l)
    {Z F A D : STerm} (hZ : Conv Z (U j)) (hF : CLe (U (j - 1)) F)
    (hp : Prec (.app (.app .s A) D) F) {Zf Ff : STerm} (hh : Hist (.app D Z) (.app A Z) Zf Ff)
    (hZl : CLe Zf (U l)) (hZf : CLe (U (j + 1)) Zf) : Conv D (U (j - 1)) := by
  have h0 : CLe (U 0) Z := (hU.le (Nat.zero_le j) (by omega)).conv_right hZ.symm
  have hrec := hU.rc j hj hjl
  have hz : CLt Z (U (j + 1)) := (hU.step hjl).conv_left hZ.symm
  have hDZl : CLe (.app D Z) (U l) := hh.le.trans hZl
  have hD : CLe (.app D Z) (U (j + 1)) := next_le hU hj hjl h0 hz hDZl
  have hD' : CLe (.app D Z) (.app (U (j - 1)) Z) :=
    hD.conv_right (hrec.trans (conv_appR hZ.symm))
  obtain ⟨e, he1, he2, -⟩ := fact2 (clt_app _ _) (CLe.refl _) hD'
  have hDF : CLe D F := (clt_app _ _).le.trans (prec_le hp)
  by_contra hne
  rcases CLe.total hDF hF with h | h
  ·
    have hray : RayConv (U (j - 1)) D := ray_of_le h he1 he2
    have hadj : CLe (.app (.app .s A) D) (U (j - 1)) :=
      adj (prec_le hp) hF (CLt_of_CLe_not_conv h hne)
    have hray2 : RayConv (U (j - 1)) (.app (.app .s A) D) := ray_between hray (clt_app _ _).le hadj
    have h3 : Conv (.app (.app (.app .s A) D) Z) (.app (.app A Z) (.app D Z)) := .step (.redex _ _ _)
    have htr : CLe (.app (.app A Z) (.app D Z)) (U (j + 1)) :=
      ((CLe.refl _).conv_left h3).trans ((ray_le_app hray2 Z).trans
        ((CLe.refl _).conv_right ((conv_appR hZ).trans hrec.symm)))
    have := trap hU hj hjl (h0.trans (clt_app D Z).le) htr hh hZl
    exact CLt.irrefl _ (((clt_app _ _).trans_le this).trans_le hZf)
  ·
    have hray : RayConv D (U (j - 1)) := ray_of_le h he2 he1
    have := ray_strict hray (fun hc => hne hc) (z := Z)
    exact CLt.irrefl _ (this.trans_le hD')

theorem Hist.append {X f Z1 F1 Z F : STerm} (h1 : Hist X f Z1 F1) (h2 : Hist Z1 F1 Z F) :
    Hist X f Z F := by
  induction h2 with
  | nil => exact h1
  | step _ hp ih => exact .step ih hp

theorem Hist.first {X f Z F : STerm} (h : Hist X f Z F) :
    (Z = X ∧ F = f) ∨ ∃ A B, Prec (.app (.app .s A) B) f ∧ Hist (.app B X) (.app A X) Z F := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @step Z F A B hh hp ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨A0, B0, h0, h1⟩
    · exact Or.inr ⟨A, B, hp, .nil⟩
    · exact Or.inr ⟨A0, B0, h0, .step h1 hp⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem stable_rayN {f : STerm} (hf : Stable f) : ∀ (k : ℕ) {p : STerm}, RayN k f p → p = f
  | 0, _, h => h.symm
  | _ + 1, _, ⟨_, ⟨x, hx⟩, _⟩ => (hf x _ hx).elim

theorem stable_no_interior {f z r : STerm} (hf : Stable f) (hzr : CLt z r) (hr : CLe r (.app f z)) :
    Conv r (.app f z) := by
  obtain ⟨k, p, hk, hp⟩ := fact1 hzr hr
  rw [stable_rayN hf k hk] at hp
  exact CLe.antisymm hr hp

theorem cold_unary {f z c : STerm} (hz : Cold z) (hzc : CLt z (.app .s c))
    (hc : CLe (.app .s c) (.app f z)) : Conv c z := by
  have h1 : CLe c z := heavy_cold hz hc
  by_contra hne
  have h2 : CLt c z := CLt_of_CLe_not_conv h1 hne
  have h3 : Conv z (.app .s c) := HeadC.imm (A := .app .s c) (Or.inl (heval_Sb c)) h2 hzc.le
  exact CLt.irrefl _ (hzc.trans_le ((CLe.refl _).conv_left h3))

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def UFin (z t : STerm) : Prop :=
  ∃ L : List STerm, ∀ c, CLt z (.app .s c) → CLe (.app .s c) t → ∃ c' ∈ L, Conv c c'

theorem UFin.conv {z t t' : STerm} (h : UFin z t) (ht : Conv t t') : UFin z t' := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun c h1 h2 => hL c h1 (h2.conv_right ht.symm)⟩

theorem UFin.split {z w t : STerm} (hwt : CLe w t) (h1 : UFin z w) (h2 : UFin w t) :
    UFin z t := by
  obtain ⟨L1, hL1⟩ := h1
  obtain ⟨L2, hL2⟩ := h2
  refine ⟨L1 ++ L2, fun c hc1 hc2 => ?_⟩
  by_cases h : CLe (.app .s c) w
  · obtain ⟨c', hm, hc⟩ := hL1 c hc1 h
    exact ⟨c', List.mem_append_left _ hm, hc⟩
  · rcases CLe.total hc2 hwt with h' | h'
    · exact absurd h' h
    · have hlt : CLt w (.app .s c) :=
        CLt_of_CLe_not_conv h' (fun e => h ((CLe.refl w).conv_left e))
      obtain ⟨c', hm, hc⟩ := hL2 c hlt hc2
      exact ⟨c', List.mem_append_right _ hm, hc⟩

theorem cold_of_unary_cut {u b : STerm} (h : CLe (.app .s b) u) : Cold u := by
  intro hr
  obtain ⟨k, hk⟩ := rayReach_iff.1 hr
  obtain ⟨j, u', hj, hu', hc⟩ := ray_visits k hk (S_le _) h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨u'', h1, h2⟩ := RayN.split hk
  rw [RayN.det h1 hu'] at h2
  cases d with
  | zero =>
    have e : u' = .s := h2
    subst e
    have := conv_s_iff.1 hc.symm
    cases this
  | succ d =>
    obtain ⟨y, hy, -⟩ := h2
    obtain ⟨y', hy', -⟩ := BT_rayStep (conv_BT hc) hy
    exact not_rayStep_Sb b y' hy'

theorem cold_zT2 (z : STerm) : Cold (.app z (.app T2 z)) := by
  by_cases hz : Cold z
  · exact cold_up hz ((clt_app T2 z).trans_le (clt_app z _).le).le
  · have h : RayConv z .s := rayConv_s_iff.2 (not_not.1 hz)
    exact cold_of_unary_cut (ray_le_app h (.app T2 z))

theorem heval_G0z (z : STerm) :
    HEval (.app (G 0) z) (.app (.app .s (.app T2 z)) (.app z (.app T2 z))) :=
  .jump heval_G_zero (.jump (.unary heval_T2) (heval_lit _ _))

theorem heval_Gsz (m : ℕ) (z : STerm) :
    HEval (.app (G (m + 1)) z) (.app (.app .s z) (.app (G m) z)) :=
  .jump (heval_G_succ m) (heval_lit _ _)

theorem cold_G (z : STerm) : ∀ j, Cold (.app (G j) z)
  | 0 => fun hr => by
    rcases ReflTransGen.cases_head hr with h | ⟨c, ⟨x, hx⟩, hcs⟩
    · cases h
    · obtain ⟨-, e⟩ := heval_bin_inj hx (heval_G0z z)
      subst e
      exact cold_zT2 z hcs
  | m + 1 => fun hr => by
    rcases ReflTransGen.cases_head hr with h | ⟨c, ⟨x, hx⟩, hcs⟩
    · cases h
    · obtain ⟨-, e⟩ := heval_bin_inj hx (heval_Gsz m z)
      subst e
      exact cold_G z m hcs

theorem rayStep_Zs (s : ℕ × ℕ) : RayStep (Zs (zstep s)) (Zs s) := ⟨_, heval_Zs s⟩

theorem Zs_lt (z : STerm) : ∀ (d : ℕ) (s : ℕ × ℕ), CLt (.app (Zs (zstep^[d + 1] s)) z) (.app (Zs s) z)
  | 0, s => ray_step_lt (rayStep_Zs s) z
  | d + 1, s => by
    have h := Zs_lt z d (zstep s)
    rw [← Function.iterate_succ_apply] at h
    exact h.trans_le (ray_step_lt (rayStep_Zs s) z).le

theorem Zs_lt' (z : STerm) (s : ℕ × ℕ) {i j : ℕ} (h : i < j) :
    CLt (.app (Zs (zstep^[j] s)) z) (.app (Zs (zstep^[i] s)) z) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  have := Zs_lt z d (zstep^[i] s)
  rwa [← Function.iterate_add_apply, Nat.add_comm (d + 1) i, ← Nat.add_assoc] at this

theorem Zs_le (z : STerm) (s : ℕ × ℕ) (j : ℕ) : CLe (.app (Zs (zstep^[j] s)) z) (.app (Zs s) z) := by
  cases j with
  | zero => exact CLe.refl _
  | succ d => exact (Zs_lt z d s).le

theorem cold_Zs (s : ℕ × ℕ) (z : STerm) : Cold (.app (Zs s) z) := by
  intro hr
  obtain ⟨k, hk⟩ := rayReach_iff.1 hr
  have hv : ∀ j, ∃ i, i ≤ k ∧ ∃ u, RayN i (.app (Zs s) z) u ∧ Conv u (.app (Zs (zstep^[j] s)) z) := by
    intro j
    obtain ⟨i, u, hi, hu, hc⟩ := ray_visits k hk (S_le _) (Zs_le z s j)
    exact ⟨i, hi, u, hu, hc⟩
  choose g hg using hv
  obtain ⟨a, -, b, -, hab, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (k + 2)) (t := Finset.range (k + 1)) (by simp) (f := g)
    (fun j _ => by simpa using Nat.lt_succ_of_le (hg j).1)
  obtain ⟨-, ua, hua, hca⟩ := hg a
  obtain ⟨-, ub, hub, hcb⟩ := hg b
  rw [he] at hua
  rw [RayN.det hua hub] at hca
  have hc := hca.symm.trans hcb
  rcases lt_or_gt_of_ne hab with h | h
  · exact CLt.irrefl _ ((Zs_lt' z s h).conv_right hc)
  · exact CLt.irrefl _ ((Zs_lt' z s h).conv_right hc.symm)

theorem conv_Zs_app (s : ℕ × ℕ) (z : STerm) :
    Conv (.app (Zs s) z) (.app (.app (G (zlab s)) z) (.app (Zs (zstep s)) z)) :=
  (conv_appL (conv_of_reflTransGen (heval_Zs s).redStar)).trans (.step (.redex _ _ _))

theorem ufin_pair (s : ℕ × ℕ) (z : STerm) : UFin z (.app (Zs s) z) := by
  refine ⟨[], fun c h1 h2 => ?_⟩
  exfalso
  have step : ∀ s', CLe (.app .s c) (.app (Zs s') z) →
      CLe (.app .s c) (.app (Zs (zstep s')) z) := by
    intro s' h
    by_contra hn
    have hwt : CLe (.app (Zs (zstep s')) z) (.app (Zs s') z) := (ray_step_lt (rayStep_Zs s') z).le
    rcases CLe.total h hwt with h' | h'
    · exact hn h'
    have hlt : CLt (.app (Zs (zstep s')) z) (.app .s c) :=
      CLt_of_CLe_not_conv h' (fun e => hn ((CLe.refl _).conv_left e))
    have hcw := cold_unary (cold_Zs (zstep s') z) hlt (h.conv_right (conv_Zs_app s' z))
    have h3 : CLe (.app .s (.app (Zs (zstep s')) z))
        (.app (.app (G (zlab s')) z) (.app (Zs (zstep s')) z)) :=
      (h.conv_right (conv_Zs_app s' z)).conv_left (conv_appR hcw)
    exact cold_iff.1 (cold_G z _) (meet_S (Or.inl h3))
  have all : ∀ j, CLe (.app .s c) (.app (Zs (zstep^[j] s)) z) := by
    intro j
    induction j with
    | zero => exact h2
    | succ j ih => rw [Function.iterate_succ_apply']; exact step _ ih
  obtain ⟨k, p, hk, hp⟩ := fact1 h1 h2
  have e : p = Zs (zstep^[k] s) := RayN.det hk (rayN_Zs k s)
  subst e
  have h4 := all (k + 1)
  rw [Function.iterate_succ_apply'] at h4
  exact CLt.irrefl _ (((ray_step_lt (rayStep_Zs _) z).trans_le hp).trans_le h4)

theorem ufin_stable {f z : STerm} (hf : Stable f) : UFin z (.app f z) := by
  classical
  by_cases h : ∃ c0, Conv (.app .s c0) (.app f z)
  · obtain ⟨c0, hc0⟩ := h
    exact ⟨[c0], fun c h1 h2 => ⟨c0, List.mem_singleton_self _,
      conv_Sx_iff.1 ((stable_no_interior hf h1 h2).trans hc0.symm)⟩⟩
  · exact ⟨[], fun c h1 h2 => (h ⟨c, stable_no_interior hf h1 h2⟩).elim⟩

theorem ufin_ret {f z : STerm} (h : Ret (f, z)) : UFin z (.app f z) :=
  ⟨[z], fun _ h1 h2 => ⟨z, List.mem_singleton_self _,
    cold_unary (Internal.of_reach h.2 h.1.internal).1 h1 h2⟩⟩

theorem ufin_leaf {e : Edge} (h : Leaf e) : UFin e.2 (.app e.1 e.2) := by
  obtain ⟨f, z⟩ := e
  rcases h with h | ⟨m, n, h⟩ | h
  · exact ufin_stable h
  · subst h; exact ufin_pair (m, n) z
  · exact ufin_ret h

theorem ufin_exp {t : SpTree} {e : Edge} {P : List Edge} (h : Exp t e P) :
    (∀ e' ∈ P, Leaf e') → UFin e.2 (.app e.1 e.2) := by
  induction h with
  | leaf e => intro hl; exact ufin_leaf (hl e (List.mem_singleton_self _))
  | @node l r f z x y P Q hf _ _ ihr ihl =>
    intro hl
    have h1 := ihr (fun e' he' => hl e' (List.mem_append_left _ he'))
    have h2 := ihl (fun e' he' => hl e' (List.mem_append_right _ he'))
    have hc : Conv (.app (.app x z) (.app y z)) (.app f z) :=
      ((conv_appL (conv_of_reflTransGen hf.redStar)).trans (.step (.redex _ _ _))).symm
    exact (UFin.split (clt_app _ _).le h2 h1).conv hc

theorem ufin_edge (f z : STerm) : UFin z (.app f z) := by
  obtain ⟨t, P, hE, hL⟩ := subdiv (f, z)
  exact ufin_exp hE hL

def UCov (L : List STerm) (T : STerm) : Prop := ∀ c, CLe (.app .s c) T → ∃ c' ∈ L, Conv c c'

theorem not_unary_le_s (c : STerm) : ¬ CLe (.app .s c) .s := fun h => by
  have := conv_s_iff.1 (CLe.antisymm h (S_le _))
  cases this

theorem ufinT : ∀ T : STerm, ∃ L, UCov L T
  | .s => ⟨[], fun c h => (not_unary_le_s c h).elim⟩
  | .app f z => by
    obtain ⟨L1, hL1⟩ := ufinT z
    obtain ⟨L2, hL2⟩ := ufin_edge f z
    refine ⟨L1 ++ L2, fun c hc => ?_⟩
    by_cases h : CLe (.app .s c) z
    · obtain ⟨c', hm, hc'⟩ := hL1 c h
      exact ⟨c', List.mem_append_left _ hm, hc'⟩
    · rcases CLe.total hc (clt_app f z).le with h' | h'
      · exact absurd h' h
      · obtain ⟨c', hm, hc'⟩ := hL2 c (CLt_of_CLe_not_conv h' (fun e => h ((CLe.refl z).conv_left e))) hc
        exact ⟨c', List.mem_append_right _ hm, hc'⟩

theorem UCov.mono {L : List STerm} {T T' : STerm} (h : UCov L T') (hT : CLe T T') : UCov L T :=
  fun c hc => h c (hc.trans hT)

noncomputable def ucount (T : STerm) : ℕ := by
  classical
  exact Nat.find (p := fun n => ∃ L : List STerm, L.length = n ∧ UCov L T)
    (by obtain ⟨L, hL⟩ := ufinT T; exact ⟨_, L, rfl, hL⟩)

theorem ucount_spec (T : STerm) : ∃ L : List STerm, L.length = ucount T ∧ UCov L T := by
  classical
  unfold ucount
  exact Nat.find_spec (p := fun n => ∃ L : List STerm, L.length = n ∧ UCov L T) _

theorem ucount_min {T : STerm} {L : List STerm} (h : UCov L T) : ucount T ≤ L.length := by
  classical
  unfold ucount
  exact Nat.find_min' (p := fun n => ∃ L : List STerm, L.length = n ∧ UCov L T) _ ⟨L, rfl, h⟩

theorem ucount_mono {T T' : STerm} (hT : CLe T T') : ucount T ≤ ucount T' := by
  obtain ⟨L, hl, hL⟩ := ucount_spec T'
  exact hl ▸ ucount_min (hL.mono hT)

theorem ucount_conv {T T' : STerm} (h : Conv T T') : ucount T = ucount T' :=
  le_antisymm (ucount_mono ((CLe.refl T).conv_right h)) (ucount_mono ((CLe.refl T').conv_right h.symm))

theorem ucount_lt {c f : STerm} (h : CLe (.app .s c) f) : ucount c < ucount f := by
  classical
  obtain ⟨L, hl, hL⟩ := ucount_spec f
  obtain ⟨c', hm, hc⟩ := hL c h
  have hcov : UCov (L.erase c') c := by
    intro d hd
    have hdf : CLe (.app .s d) f := hd.trans ((clt_app .s c).le.trans h)
    obtain ⟨d', hm', hd'⟩ := hL d hdf
    refine ⟨d', ?_, hd'⟩
    by_cases e : d' = c'
    · subst e
      have h1 : Conv d c := hd'.trans hc.symm
      exact (CLt.irrefl _ ((clt_app .s c).trans_le (hd.conv_left (conv_appR h1)))).elim
    · exact (List.mem_erase_of_ne e).2 hm'
  have h1 := ucount_min hcov
  rw [List.length_erase_of_mem hm] at h1
  have : 0 < L.length := List.length_pos_of_mem hm
  omega

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def UnaryH (p : STerm) : Prop := ∃ c, HEval p (.app .s c)

def UnordH (p : STerm) : Prop := ∃ a b, HEval p (.app (.app .s a) b) ∧ ¬ CLe a b

def InQ (f : STerm) : Prop := ∀ p, Prec p f → ¬ UnaryH p ∧ ¬ UnordH p

theorem InQ.prec {f p : STerm} (h : InQ f) (hp : Prec p f) : InQ p :=
  fun q hq => h q (hq.trans hp)

theorem InQ.conv {f f' : STerm} (h : InQ f) (hc : Conv f f') : InQ f' :=
  fun q hq => h q (prec_conv hq hc.symm)

theorem not_InQ_unary {c f : STerm} (h : Prec (.app .s c) f) : ¬ InQ f :=
  fun hq => (hq _ h).1 ⟨c, heval_Sb c⟩

theorem not_InQ_unord {a b f : STerm} (h : Prec (.app (.app .s a) b) f) (hab : ¬ CLe a b) :
    ¬ InQ f :=
  fun hq => (hq _ h).2 ⟨a, b, heval_lit a b, hab⟩

inductive SD : STerm → STerm → Prop
  | unary {c f : STerm} : Prec (.app .s c) f → SD c f
  | unord {a b f : STerm} : Prec (.app (.app .s a) b) f → ¬ CLe a b → SD a f
  | left {p q f : STerm} : Prec q p → SD p f → SD q f
  | right {p f g : STerm} : SD p f → Prec f g → SD p g
  | trans {p q f : STerm} : SD p q → SD q f → SD p f

structure StageOK {α : Type} [LinearOrder α] (st : STerm → α) : Prop where
  mono : ∀ {p f : STerm}, CLe p f → st p ≤ st f
  unord : ∀ {a b f : STerm}, Prec (.app (.app .s a) b) f → ¬ CLe a b → st a < st f ∨ (st a ≤ st f ∧ InQ a)

open Classical in
noncomputable def qind (f : STerm) : ℕ := if InQ f then 0 else 1

open Classical in
noncomputable def lam {α : Type} [LinearOrder α] (st : STerm → α) (f : STerm) : Lex (α × Lex (ℕ × ℕ)) :=
  toLex (st f, toLex (qind f, ucount f))

section
variable {α : Type} [LinearOrder α] {st : STerm → α}

theorem qind_le1 (p : STerm) : qind p ≤ 1 := by unfold qind; split <;> omega

theorem qind_le {p f : STerm} (h : Prec p f) : qind p ≤ qind f := by
  by_cases hf : InQ f
  · have : qind p = 0 := by unfold qind; simp [hf.prec h]
    omega
  · have : qind f = 1 := by unfold qind; simp [hf]
    have := qind_le1 p
    omega

theorem lam_le (hs : StageOK st) {p f : STerm} (h : Prec p f) : lam st p ≤ lam st f := by
  unfold lam
  refine Prod.Lex.toLex_le_toLex'.2 ⟨hs.mono (prec_le h), fun _ => ?_⟩
  exact Prod.Lex.toLex_le_toLex'.2 ⟨qind_le h, fun _ => ucount_mono (prec_le h)⟩

theorem lam_lt_unary (hs : StageOK st) {c f : STerm} (h : Prec (.app .s c) f) :
    lam st c < lam st f := by
  have hcf : CLe c f := (clt_app .s c).le.trans (prec_le h)
  have hq : qind f = 1 := by unfold qind; simp [not_InQ_unary h]
  unfold lam
  refine Prod.Lex.toLex_lt_toLex'.2 ⟨hs.mono hcf, fun _ => ?_⟩
  refine Prod.Lex.toLex_lt_toLex'.2 ⟨?_, fun _ => ucount_lt (prec_le h)⟩
  have := qind_le1 c
  omega

theorem lam_lt_unord (hs : StageOK st) {a b f : STerm} (h : Prec (.app (.app .s a) b) f)
    (hab : ¬ CLe a b) : lam st a < lam st f := by
  have hq : qind f = 1 := by unfold qind; simp [not_InQ_unord h hab]
  unfold lam
  rcases hs.unord h hab with h1 | h1
  · exact Prod.Lex.toLex_lt_toLex'.2 ⟨h1.le, fun e => absurd e h1.ne⟩
  · refine Prod.Lex.toLex_lt_toLex'.2 ⟨h1.1, fun _ => ?_⟩
    have : qind a = 0 := by unfold qind; simp [h1.2]
    exact Prod.Lex.toLex_lt_toLex'.2 ⟨by omega, fun e => by omega⟩

theorem lam_SD (hs : StageOK st) {p f : STerm} (h : SD p f) : lam st p < lam st f := by
  induction h with
  | unary h => exact lam_lt_unary hs h
  | unord h hab => exact lam_lt_unord hs h hab
  | left h _ ih => exact (lam_le hs h).trans_lt ih
  | right _ h ih => exact ih.trans_le (lam_le hs h)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem lam_wf [WellFoundedLT α] (st : STerm → α) :
    WellFounded (fun p f : STerm => lam st p < lam st f) :=
  InvImage.wf (lam st) wellFounded_lt

theorem SD_wf [WellFoundedLT α] (hs : StageOK st) : WellFounded SD :=
  Subrelation.wf (fun h => lam_SD hs h) (lam_wf st)

end

theorem SD.conv_right {p f g : STerm} (h : SD p f) (hc : Conv f g) : SD p g :=
  .right h (Prec.refl' hc.symm)

theorem SD.conv_left {p q f : STerm} (h : SD p f) (hc : Conv p q) : SD q f :=
  .left (Prec.refl' hc) h

theorem SD.mem {D : STerm → Prop} (hD : ∀ {p f : STerm}, CLe p f → D f → D p)
    (hH : ∀ {a b f : STerm}, Prec (.app (.app .s a) b) f → D f → D a) {p f : STerm} (h : SD p f) (hf : D f) : D p := by
  induction h with
  | unary h => exact hD ((clt_app .s _).le.trans (prec_le h)) hf
  | unord h _ => exact hH h hf
  | left h _ ih => exact hD (prec_le h) (ih hf)
  | right _ h ih => exact ih (hD (prec_le h) hf)
  | trans _ _ ih1 ih2 => exact ih1 (ih2 hf)

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def UnaryOK (Ds : STerm → Prop) (X f : STerm) : Prop :=
  ∀ c, Prec (.app .s c) f → CLe c X ∨ Ds c ∨ (InLam X c ∧ InQ c ∧ Cold c)

def StartE (Ds Dr : STerm → Prop) (f X : STerm) : Prop :=
  Heavy X ∧ Dr X ∧ Dr f ∧ (Ds f ∨ (InLam X f ∧ UnaryOK Ds X f))

def IUn (Ds Dr : STerm → Prop) (T : STerm) : Prop :=
  ∀ a b, CLe (.app (.app .s a) b) T → ¬ CLe a b →
    Ds a ∨ (InLam b a ∧ Dr a ∧ InQ a ∧ Cold a)

theorem IUn.down {Ds Dr : STerm → Prop} {T U : STerm} (h : IUn Ds Dr T) (hU : CLe U T) :
    IUn Ds Dr U := fun a b hab hn => h a b (hab.trans hU) hn

theorem UnaryOK.prec {Ds : STerm → Prop} {X f p : STerm} (h : UnaryOK Ds X f) (hp : Prec p f) :
    UnaryOK Ds X p := fun c hc => h c (hc.trans hp)

theorem prec_snd {a b p : STerm} (h : Prec (.app (.app .s a) b) p) : Prec b p :=
  Prec.mv (mv_snd (heval_lit a b)) h

theorem prec_fst {a b p : STerm} (h : Prec (.app (.app .s a) b) p) (hab : CLe a b) : Prec a p :=
  Prec.mv (mv_fst (heval_lit a b) hab) h

theorem new_head {Ds Dr : STerm → Prop} {X f : STerm} (hX : Heavy X) (hI : IUn Ds Dr X)
    (hDf : ∀ t, CLe t f → Dr t) (hU : UnaryOK Ds X f) : IUn Ds Dr (.app f X) := by
  intro a b h1 hab
  have hbfX : CLe b (.app f X) := (clt_app _ _).le.trans h1
  by_cases hXb : CLt X b
  · exact (hab (heavy2 hX h1 hXb).le).elim
  have hbX : CLe b X := by
    rcases CLe.total hbfX (clt_app f X).le with h | h
    · exact h
    · by_cases hc : Conv X b
      · exact (CLe.refl b).conv_right hc.symm
      · exact (hXb (CLt_of_CLe_not_conv h hc)).elim
  by_cases hc : Conv b X
  · have h2 : CLe (.app (.app .s a) X) (.app f X) := h1.conv_left (conv_appR hc)
    have hp : Prec (.app .s a) f := (ray_Sa h2).prec
    rcases hU a hp with h3 | h3 | ⟨h3, h4, h5⟩
    · exact (hab (h3.conv_right hc.symm)).elim
    · exact Or.inl h3
    · refine Or.inr ⟨lam_mono ((CLe.refl X).conv_right hc.symm) h3,
        hDf a ((clt_app .s a).le.trans (prec_le hp)), h4, h5⟩
  · exact hI a b (adj h1 (clt_app f X).le (CLt_of_CLe_not_conv hbX hc)) hab

structure FiltHyp (Ds Dr : STerm → Prop) : Prop where
  ds_down : ∀ {p f : STerm}, CLe p f → Ds f → Ds p
  dr_down : ∀ {p f : STerm}, CLe p f → Dr f → Dr p
  ds_head : ∀ {a b f : STerm}, Prec (.app (.app .s a) b) f → Ds f → Ds a
  sub : ∀ {t : STerm}, Ds t → Dr t
  ds_I : ∀ {t : STerm}, Ds t → IUn Ds Dr t

  hM : ∀ {f X T : STerm}, StartE Ds Dr f X → InM X f T → Dr T

def Inv3 (Ds : STerm → Prop) (V p : STerm) : Prop :=
  ∀ a b, Prec (.app (.app .s a) b) p → ¬ CLe a b → (Ds a ∧ Ds b) ∨ InLam V b

def HInv (Ds Dr : STerm → Prop) (V p : STerm) : Prop :=
  Dr V ∧ Dr p ∧ IUn Ds Dr V ∧ IUn Ds Dr p ∧ Heavy V ∧ UnaryOK Ds V p ∧ Inv3 Ds V p

section
variable {Ds Dr : STerm → Prop}

theorem small_unaryOK (H : FiltHyp Ds Dr) {V a : STerm} (ha : Ds a) : UnaryOK Ds V a :=
  fun c hc => Or.inr (Or.inl (H.ds_down ((clt_app .s c).le.trans (prec_le hc)) ha))

theorem q_unaryOK {V a : STerm} (ha : InQ a) : UnaryOK Ds V a :=
  fun _ hc => (not_InQ_unary hc ha).elim

theorem small_inv3 (H : FiltHyp Ds Dr) {V a : STerm} (ha : Ds a) : Inv3 Ds V a :=
  fun _ _ h _ => Or.inl ⟨H.ds_head h ha, H.ds_down ((prec_le (prec_snd h))) ha⟩

theorem next_unary_inv3 {V A W : STerm} (hV : Heavy V) (hVW : CLe V W) :
    UnaryOK Ds W (.app A V) ∧ Inv3 Ds W (.app A V) := by
  refine ⟨fun c hc => Or.inl ((heavy1 hV hc).trans hVW), fun d e hp hde => Or.inr (Or.inl ?_)⟩
  have h1 := prec_le hp
  have he : CLe e (.app A V) := (clt_app _ _).le.trans h1
  have heV : CLe e V := by
    by_cases hVe : CLt V e
    · exact (hde (heavy2 hV h1 hVe).le).elim
    rcases CLe.total he (clt_app A V).le with h | h
    · exact h
    · by_cases hc : Conv V e
      · exact (CLe.refl e).conv_right hc.symm
      · exact (hVe (CLt_of_CLe_not_conv h hc)).elim
  exact heV.trans hVW

theorem start_of_small (H : FiltHyp Ds Dr) {V a : STerm} (hV : Heavy V) (hDV : Dr V)
    (ha : Ds a) : StartE Ds Dr a V :=
  ⟨hV, hDV, H.sub ha, Or.inl ha⟩

theorem unord_start (H : FiltHyp Ds Dr) {V p a b : STerm} (hi : HInv Ds Dr V p)
    (hp : Prec (.app (.app .s a) b) p) (hab : ¬ CLe a b) : StartE Ds Dr a V := by
  obtain ⟨hDV, -, -, hIp, hV, -, h3p⟩ := hi
  rcases hIp a b (prec_le hp) hab with h | ⟨h1, h2, h4, -⟩
  · exact start_of_small H hV hDV h
  · rcases h3p a b hp hab with ⟨h5, -⟩ | h5
    · exact start_of_small H hV hDV h5
    · exact ⟨hV, hDV, h2, Or.inr ⟨lam_trans h5 h1, q_unaryOK h4⟩⟩

theorem start_IUn (H : FiltHyp Ds Dr) {V a : STerm} (hs : StartE Ds Dr a V) (hIV : IUn Ds Dr V) :
    Dr (.app a V) ∧ IUn Ds Dr (.app a V) := by
  refine ⟨H.hM hs ⟨V, a, a, .nil, Prec.refl' (.refl _), (clt_app a V).le, CLe.refl _⟩, ?_⟩
  obtain ⟨hV, -, hDa, h⟩ := hs
  rcases h with ha | ⟨-, hU⟩
  · exact new_head hV hIV (fun t ht => H.sub (H.ds_down ht ha)) (small_unaryOK H ha)
  · exact new_head hV hIV (fun t ht => H.dr_down ht hDa) hU

theorem hist_inv (H : FiltHyp Ds Dr) {X f : STerm} (hs : StartE Ds Dr f X) (hIX : IUn Ds Dr X)
    (hIf : IUn Ds Dr f) {Z F : STerm} (hh : Hist X f Z F) : HInv Ds Dr Z F := by
  induction hh with
  | nil =>
    obtain ⟨hX, hDX, hDf, h⟩ := hs
    rcases h with h | ⟨hfl, h⟩
    · exact ⟨hDX, hDf, hIX, hIf, hX, small_unaryOK H h, small_inv3 H h⟩
    · exact ⟨hDX, hDf, hIX, hIf, hX, h, fun a b hp _ =>
        Or.inr (lam_down hfl ((clt_app _ _).le.trans (prec_le hp)))⟩
  | @step V p a b hh hp ih =>
    have hi := ih
    obtain ⟨hDV, hDp, hIV, hIp, hV, hUp, h3p⟩ := ih
    have hXV : CLe X V := hh.le
    have hVb : CLe V (.app b V) := (clt_app b V).le
    have hpb : Prec b p := prec_snd hp
    have hbp : CLe b p := prec_le hpb
    have hDbV : Dr (.app b V) := H.hM hs ⟨V, p, b, hh, hpb, hXV.trans hVb, CLe.refl _⟩
    have hIbV : IUn Ds Dr (.app b V) :=
      new_head hV hIV (fun t ht => H.dr_down (ht.trans hbp) hDp) (hUp.prec hpb)
    have key : Dr (.app a V) ∧ IUn Ds Dr (.app a V) := by
      by_cases hab : CLe a b
      · have hpa : Prec a p := prec_fst hp hab
        have hap : CLe a p := prec_le hpa
        exact ⟨H.hM hs ⟨V, p, a, hh, hpa, hXV.trans (clt_app a V).le, CLe.refl _⟩,
          new_head hV hIV (fun t ht => H.dr_down (ht.trans hap) hDp) (hUp.prec hpa)⟩
      · exact start_IUn H (unord_start H hi hp hab) hIV
    obtain ⟨u1, u2⟩ := next_unary_inv3 (Ds := Ds) (A := a) hV hVb
    exact ⟨hDbV, key.1, hIbV, key.2, heavy_up hV hVb, u1, u2⟩

theorem hist_mem (H : FiltHyp Ds Dr) {X f T : STerm} (hs : StartE Ds Dr f X)
    (hIX : IUn Ds Dr X) (hIf : IUn Ds Dr f) (hT : InM X f T) : Dr T ∧ IUn Ds Dr T := by
  refine ⟨H.hM hs hT, ?_⟩
  obtain ⟨Z, F, L, hh, hL, -, hTL⟩ := hT
  obtain ⟨-, hDF, hIZ, -, hZ, hU, -⟩ := hist_inv H hs hIX hIf hh
  exact (new_head hZ hIZ (fun t ht => H.dr_down (ht.trans (prec_le hL)) hDF) (hU.prec hL)).down hTL

theorem hist_unord (H : FiltHyp Ds Dr) {X f : STerm} (hs : StartE Ds Dr f X)
    (hIX : IUn Ds Dr X) (hIf : IUn Ds Dr f) {Z F a b : STerm} (hh : Hist X f Z F)
    (hp : Prec (.app (.app .s a) b) F) (hab : ¬ CLe a b) :
    StartE Ds Dr a Z ∧ ((Ds a ∧ Ds b) ∨ InLam Z b) := by
  have hi := hist_inv H hs hIX hIf hh
  exact ⟨unord_start H hi hp hab, hi.2.2.2.2.2.2 a b hp hab⟩

end

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

structure StageP (D : STerm → Prop) : Prop where
  down : ∀ {p f : STerm}, CLe p f → D f → D p
  head : ∀ {a b : STerm}, D (.app (.app .s a) b) → D a

inductive DSucc (Ds B : STerm → Prop) : STerm → Prop
  | small {t : STerm} : Ds t → DSucc Ds B t
  | light {f z : STerm} : Light z → DSucc Ds B z → Ds f → (Stable f ∨ B f) → DSucc Ds B (.app f z)
  | hist {f X T : STerm} : Heavy X → DSucc Ds B X → DSucc Ds B f →
      (Ds f ∨ (InLam X f ∧ UnaryOK Ds X f)) → InM X f T → DSucc Ds B T
  | down {t u : STerm} : DSucc Ds B t → CLe u t → DSucc Ds B u

def Extras (Ds Dr B : STerm → Prop) : Prop :=
  ∀ F, B F → Ds F ∧ (Stable F ∨ ∃ a b, HEval F (.app (.app .s a) b) ∧ B b ∧
    ∀ z, Light z → Dr z → StartE Ds Dr (.app a z) (.app b z))

section
variable {Ds B : STerm → Prop}

theorem StageP.head' {D : STerm → Prop} (hS : StageP D) {a b f : STerm}
    (h : Prec (.app (.app .s a) b) f) (hf : D f) : D a :=
  hS.head (hS.down (prec_le h) hf)

theorem StageP.iun {D Dr : STerm → Prop} (hS : StageP D) {t : STerm} (ht : D t) : IUn D Dr t :=
  fun _ _ h _ => Or.inl (hS.head (hS.down h ht))

theorem filtHyp (hS : StageP Ds) : FiltHyp Ds (DSucc Ds B) where
  ds_down := hS.down
  dr_down := fun h hf => .down hf h
  ds_head := hS.head'
  sub := .small
  ds_I := hS.iun
  hM := fun ⟨hX, hDX, hDf, h⟩ hT => .hist hX hDX hDf h hT

theorem new_head' {Ds Dr : STerm → Prop} {X f a b : STerm} (hX : Heavy X)
    (hDf : ∀ t, CLe t f → Dr t) (hU : UnaryOK Ds X f) (h1 : CLe (.app (.app .s a) b) (.app f X))
    (hn : ¬ CLe (.app (.app .s a) b) X) (hab : ¬ CLe a b) :
    Ds a ∨ (InLam b a ∧ Dr a ∧ InQ a ∧ Cold a) := by
  have hbfX : CLe b (.app f X) := (clt_app _ _).le.trans h1
  by_cases hXb : CLt X b
  · exact (hab (heavy2 hX h1 hXb).le).elim
  have hbX : CLe b X := by
    rcases CLe.total hbfX (clt_app f X).le with h | h
    · exact h
    · by_cases hc : Conv X b
      · exact (CLe.refl b).conv_right hc.symm
      · exact (hXb (CLt_of_CLe_not_conv h hc)).elim
  by_cases hc : Conv b X
  · have h2 : CLe (.app (.app .s a) X) (.app f X) := h1.conv_left (conv_appR hc)
    have hp : Prec (.app .s a) f := (ray_Sa h2).prec
    rcases hU a hp with h3 | h3 | ⟨h3, h4, h5⟩
    · exact (hab (h3.conv_right hc.symm)).elim
    · exact Or.inl h3
    · exact Or.inr ⟨lam_mono ((CLe.refl X).conv_right hc.symm) h3,
        hDf a ((clt_app .s a).le.trans (prec_le hp)), h4, h5⟩
  · exact (hn (adj h1 (clt_app f X).le (CLt_of_CLe_not_conv hbX hc))).elim

theorem light_I_above (hS : StageP Ds) (hB : Extras Ds (DSucc Ds B) B) {z : STerm}
    (hz : Light z) (hDz : DSucc Ds B z) :
    ∀ (k : ℕ) {F p a b : STerm}, (Stable F ∨ B F) → RayN k F p → CLe (.app p z) b → CLt z b →
      CLe (.app (.app .s a) b) (.app F z) → ¬ CLe a b →
      Ds a ∨ (InLam b a ∧ DSucc Ds B a ∧ InQ a ∧ Cold a) := by
  intro k
  induction k with
  | zero =>
    intro F p a b _ hk hp _ h1 _
    have e : F = p := hk
    subst e
    exact (CLt.irrefl _ ((clt_app _ _).trans_le (h1.trans hp))).elim
  | succ k ih =>
    intro F p a b hF hk hp hzb h1 hab
    have hbF : CLe b (.app F z) := (clt_app _ _).le.trans h1
    have hFs : ¬ Stable F := fun hst => by
      have := stable_no_interior hst hzb hbF
      exact CLt.irrefl _ ((clt_app _ _).trans_le (h1.conv_right this.symm))
    rcases hF with hF | hF
    · exact (hFs hF).elim
    obtain ⟨-, hF2⟩ := hB F hF
    rcases hF2 with hF2 | ⟨a', b', hh, hb', hst⟩
    · exact (hFs hF2).elim
    obtain ⟨y, ⟨x, hx⟩, hk'⟩ := hk
    obtain ⟨-, rfl⟩ := heval_bin_inj hx hh
    have hc : Conv (.app F z) (.app (.app a' z) (.app y z)) :=
      (conv_appL (conv_of_reflTransGen hh.redStar)).trans (.step (.redex _ _ _))
    by_cases hlow : CLe (.app (.app .s a) b) (.app y z)
    · exact ih (Or.inr hb') hk' hp hzb hlow hab
    · obtain ⟨hX, -, hDa', h⟩ := hst z hz hDz
      have hU : UnaryOK Ds (.app y z) (.app a' z) := by
        rcases h with h | ⟨-, h⟩
        · exact small_unaryOK (filtHyp (B := B) hS) h
        · exact h
      exact new_head' hX (fun t ht => .down hDa' ht) hU (h1.conv_right hc) hlow hab

theorem light_I (hS : StageP Ds) (hB : Extras Ds (DSucc Ds B) B) {f z : STerm}
    (hz : Light z) (hDz : DSucc Ds B z) (hIz : IUn Ds (DSucc Ds B) z) (hf : Ds f)
    (hF : Stable f ∨ B f) : IUn Ds (DSucc Ds B) (.app f z) := by
  intro a b h1 hab
  by_cases hlow : CLe (.app (.app .s a) b) z
  · exact hIz a b hlow hab
  have hbfz : CLe b (.app f z) := (clt_app _ _).le.trans h1
  rcases CLe.total hbfz (clt_app f z).le with hbz | hzb
  · by_cases hc : Conv b z
    · have h2 : CLe (.app (.app .s a) z) (.app f z) := h1.conv_left (conv_appR hc)
      have hp : Prec (.app .s a) f := (ray_Sa h2).prec
      exact Or.inl (hS.down ((clt_app .s a).le.trans (prec_le hp)) hf)
    · exact (hlow (adj h1 (clt_app f z).le (CLt_of_CLe_not_conv hbz hc))).elim
  · by_cases hc : Conv z b
    · have h2 : CLe (.app (.app .s a) z) (.app f z) := h1.conv_left (conv_appR hc.symm)
      have hp : Prec (.app .s a) f := (ray_Sa h2).prec
      exact Or.inl (hS.down ((clt_app .s a).le.trans (prec_le hp)) hf)
    · have hzb' := CLt_of_CLe_not_conv hzb hc
      obtain ⟨k, p, hk, hp⟩ := fact1 hzb' hbfz
      exact light_I_above hS hB hz hDz k hF hk hp hzb' h1 hab

theorem iun_DSucc (hS : StageP Ds) (hB : Extras Ds (DSucc Ds B) B) {T : STerm}
    (hT : DSucc Ds B T) : IUn Ds (DSucc Ds B) T := by
  induction hT with
  | small h => exact hS.iun h
  | light hz hDz hf hF ihz => exact light_I hS hB hz hDz ihz hf hF
  | hist hX hDX hDf h hT ihX ihf =>
    exact (hist_mem (filtHyp hS) ⟨hX, hDX, hDf, h⟩ ihX ihf hT).2
  | down _ hu ih => exact ih.down hu

theorem stageP_DSucc (hS : StageP Ds) (hB : Extras Ds (DSucc Ds B) B) : StageP (DSucc Ds B) where
  down := fun h hf => .down hf h
  head := by
    intro a b h
    by_cases hab : CLe a b
    · exact .down h (hab.trans (clt_app _ _).le)
    · rcases iun_DSucc hS hB h a b (CLe.refl _) hab with h1 | ⟨-, h1, -⟩
      · exact .small h1
      · exact h1

theorem DSucc.mono_small {t : STerm} (h : Ds t) : DSucc Ds B t := .small h

end

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def NoB (_ : STerm) : Prop := False

def D0 : ℕ → STerm → Prop
  | 0 => fun t => Conv t .s
  | n + 1 => DSucc (D0 n) NoB

def Dω (t : STerm) : Prop := ∃ n, D0 n t

def D1 (B1 B2 : STerm → Prop) : ℕ → STerm → Prop
  | 0 => Dω
  | 1 => DSucc Dω B1
  | 2 => DSucc (DSucc Dω B1) B2
  | n + 3 => DSucc (D1 B1 B2 (n + 2)) NoB

theorem extras_NoB {Ds Dr : STerm → Prop} : Extras Ds Dr NoB := fun _ h => h.elim

theorem not_Sab_le_s {a b : STerm} (h : CLe (.app (.app .s a) b) .s) : False := by
  have := conv_s_iff.1 (CLe.antisymm h (S_le _))
  cases this

theorem stageP_S : StageP (fun t => Conv t .s) where
  down := fun h hf => CLe.antisymm (h.conv_right hf) (S_le _)
  head := fun h => by have := conv_s_iff.1 h; cases this

theorem stageP_D0 : ∀ n, StageP (D0 n)
  | 0 => stageP_S
  | n + 1 => stageP_DSucc (stageP_D0 n) extras_NoB

theorem stageP_Dω : StageP Dω where
  down := fun h ⟨n, hn⟩ => ⟨n, (stageP_D0 n).down h hn⟩
  head := fun ⟨n, hn⟩ => ⟨n, (stageP_D0 n).head hn⟩

section
open Classical
variable {B1 B2 : STerm → Prop}

structure ExtrasOK (B1 B2 : STerm → Prop) : Prop where
  e1 : Extras Dω (DSucc Dω B1) B1
  e2 : Extras (DSucc Dω B1) (DSucc (DSucc Dω B1) B2) B2

theorem stageP_D1 (hE : ExtrasOK B1 B2) : ∀ n, StageP (D1 B1 B2 n)
  | 0 => stageP_Dω
  | 1 => stageP_DSucc stageP_Dω hE.e1
  | 2 => stageP_DSucc (stageP_DSucc stageP_Dω hE.e1) hE.e2
  | n + 3 => stageP_DSucc (stageP_D1 hE (n + 2)) extras_NoB

theorem D0_succ {n : ℕ} {t : STerm} (h : D0 n t) : D0 (n + 1) t := DSucc.small h

theorem D0_mono {m n : ℕ} (hmn : m ≤ n) {t : STerm} (h : D0 m t) : D0 n t := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact D0_succ ih

theorem D1_succ : ∀ {n : ℕ} {t : STerm}, D1 B1 B2 n t → D1 B1 B2 (n + 1) t
  | 0, _, h => DSucc.small h
  | 1, _, h => DSucc.small h
  | 2, _, h => DSucc.small (Ds := D1 B1 B2 2) h
  | _ + 3, _, h => DSucc.small h

theorem D1_mono {m n : ℕ} (hmn : m ≤ n) {t : STerm} (h : D1 B1 B2 m t) : D1 B1 B2 n t := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact D1_succ ih

theorem unord_succ {Ds B : STerm → Prop} (hS : StageP Ds) (hB : Extras Ds (DSucc Ds B) B)
    {a b f : STerm} (hf : DSucc Ds B f) (h : Prec (.app (.app .s a) b) f) (hab : ¬ CLe a b) :
    Ds a ∨ (DSucc Ds B a ∧ InQ a) := by
  rcases iun_DSucc hS hB hf a b (prec_le h) hab with h1 | ⟨-, h2, h3, -⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h2, h3⟩

noncomputable def stg (B1 B2 : STerm → Prop) (t : STerm) : Lex (ℕ × ℕ) :=
  if h : ∃ n, D0 n t then toLex (0, Nat.find h)
  else if h' : ∃ n, D1 B1 B2 n t then toLex (1, Nat.find h') else toLex (2, 0)

theorem stg_of_D0 {t : STerm} (hex : ∃ n, D0 n t) : stg B1 B2 t = toLex (0, Nat.find hex) := by
  unfold stg
  split
  · rfl
  · contradiction

theorem stg_of_D1 {t : STerm} (hex : ¬ ∃ n, D0 n t) (hex' : ∃ n, D1 B1 B2 n t) :
    stg B1 B2 t = toLex (1, Nat.find hex') := by
  unfold stg
  split
  · contradiction
  · rfl

theorem stg_D0 {n : ℕ} {t : STerm} (h : D0 n t) : stg B1 B2 t ≤ toLex (0, n) := by
  have hex : ∃ n, D0 n t := ⟨n, h⟩
  rw [stg_of_D0 hex]
  exact Prod.Lex.toLex_le_toLex'.2 ⟨le_rfl, fun _ => Nat.find_min' hex h⟩

theorem stg_D1 {n : ℕ} {t : STerm} (h : D1 B1 B2 n t) : stg B1 B2 t ≤ toLex (1, n) := by
  by_cases hex : ∃ n, D0 n t
  · rw [stg_of_D0 hex]
    exact Prod.Lex.toLex_le_toLex'.2 ⟨by simp, fun e => by simp at e⟩
  · have hex' : ∃ n, D1 B1 B2 n t := ⟨n, h⟩
    rw [stg_of_D1 hex hex']
    exact Prod.Lex.toLex_le_toLex'.2 ⟨le_rfl, fun _ => Nat.find_min' hex' h⟩

theorem stg_le_top (t : STerm) : stg B1 B2 t ≤ toLex (2, 0) := by
  unfold stg
  split
  · exact Prod.Lex.toLex_le_toLex'.2 ⟨by simp, fun e => by simp at e⟩
  · split
    · exact Prod.Lex.toLex_le_toLex'.2 ⟨by simp, fun e => by simp at e⟩
    · exact le_rfl

theorem lt01 (m n : ℕ) : (toLex (0, m) : Lex (ℕ × ℕ)) < toLex (1, n) :=
  Prod.Lex.toLex_lt_toLex'.2 ⟨by simp, fun e => by simp at e⟩

theorem ltn (i m n : ℕ) (h : m < n) : (toLex (i, m) : Lex (ℕ × ℕ)) < toLex (i, n) :=
  Prod.Lex.toLex_lt_toLex'.2 ⟨le_rfl, fun _ => h⟩

theorem stg_mono (hE : ExtrasOK B1 B2) {p f : STerm} (h : CLe p f) : stg B1 B2 p ≤ stg B1 B2 f := by
  conv_rhs => unfold stg
  split
  · next hex => exact stg_D0 ((stageP_D0 _).down h (Nat.find_spec hex))
  · split
    · next _ hex => exact stg_D1 ((stageP_D1 hE _).down h (Nat.find_spec hex))
    · exact stg_le_top p

theorem stageOK_stg (hE : ExtrasOK B1 B2) (hcov : ∀ t, (∃ n, D0 n t) ∨ ∃ n, D1 B1 B2 n t) :
    StageOK (stg B1 B2) where
  mono := stg_mono hE
  unord := by
    intro a b f h hab
    have hsa : ∀ {r : Lex (ℕ × ℕ)}, stg B1 B2 a < r → r ≤ stg B1 B2 f →
        stg B1 B2 a < stg B1 B2 f ∨ (stg B1 B2 a ≤ stg B1 B2 f ∧ InQ a) :=
      fun h1 h2 => Or.inl (lt_of_lt_of_le h1 h2)
    have hsb : ∀ {r : Lex (ℕ × ℕ)}, stg B1 B2 a ≤ r → r = stg B1 B2 f → InQ a →
        stg B1 B2 a < stg B1 B2 f ∨ (stg B1 B2 a ≤ stg B1 B2 f ∧ InQ a) :=
      fun h1 h2 hq => Or.inr ⟨h2 ▸ h1, hq⟩
    by_cases hex : ∃ n, D0 n f
    · have hfs : stg B1 B2 f = toLex (0, Nat.find hex) := stg_of_D0 hex
      have hfn := Nat.find_spec hex
      rcases hn : Nat.find hex with _ | m
      · rw [hn] at hfn
        exact (not_Sab_le_s ((prec_le h).conv_right hfn)).elim
      · rw [hn] at hfn hfs
        rcases unord_succ (stageP_D0 m) extras_NoB hfn h hab with h1 | ⟨h1, h2⟩
        · exact hsa ((stg_D0 h1).trans_lt (ltn 0 m (m + 1) (by omega))) hfs.ge
        · exact hsb (stg_D0 (n := m + 1) h1) hfs.symm h2
    · rcases hcov f with h0 | hex'
      · exact (hex h0).elim
      have hfs : stg B1 B2 f = toLex (1, Nat.find hex') := stg_of_D1 hex hex'
      have hfn := Nat.find_spec hex'
      rcases hn : Nat.find hex' with _ | _ | _ | m
      · rw [hn] at hfn
        exact (hex hfn).elim
      · rw [hn] at hfn hfs
        rcases unord_succ stageP_Dω hE.e1 hfn h hab with ⟨k, h1⟩ | ⟨h1, h2⟩
        · exact hsa ((stg_D0 h1).trans_lt (lt01 k 1)) hfs.ge
        · exact hsb (stg_D1 (n := 1) h1) hfs.symm h2
      · rw [hn] at hfn hfs
        rcases unord_succ (stageP_DSucc stageP_Dω hE.e1) hE.e2 hfn h hab with h1 | ⟨h1, h2⟩
        · exact hsa ((stg_D1 (n := 1) h1).trans_lt (ltn 1 1 2 (by omega))) hfs.ge
        · exact hsb (stg_D1 (n := 2) h1) hfs.symm h2
      · rw [hn] at hfn hfs
        rcases unord_succ (stageP_D1 hE (m + 2)) extras_NoB hfn h hab with h1 | ⟨h1, h2⟩
        · exact hsa ((stg_D1 h1).trans_lt (ltn 1 (m + 2) (m + 3) (by omega))) hfs.ge
        · exact hsb (stg_D1 (n := m + 3) h1) hfs.symm h2

theorem SD_wf_family (hE : ExtrasOK B1 B2) (hcov : ∀ t, (∃ n, D0 n t) ∨ ∃ n, D1 B1 B2 n t) :
    WellFounded SD :=
  SD_wf (stageOK_stg hE hcov)

end

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def EdgeR (Φs : STerm → STerm → Prop) (Ds Dr B : STerm → Prop) (g u : STerm) : Prop :=
  Φs g u ∨ (Ds g ∧ Light u ∧ Dr u ∧ (Stable g ∨ ∃ g0, B g0 ∧ Conv g0 g)) ∨
    ∃ f X, StartE Ds Dr f X ∧ Orig X f g u

theorem stable_conv {g g' : STerm} (h : Stable g) (hc : Conv g g') : Stable g' := fun x y hx => by
  obtain ⟨x', y', h1, -, -⟩ := heval_conv_bin hc.symm hx
  exact h x' y' h1

theorem cle_of_conv {a b : STerm} (h : Conv a b) : CLe b a := (CLe.refl a).conv_left h

theorem AllE.mono {Φ Ψ : STerm → STerm → Prop} (h : ∀ g u, Φ g u → Ψ g u) {b t : STerm}
    (hA : AllE Φ b t) : AllE Ψ b t := fun g u h1 h2 => h g u (hA g u h1 h2)

theorem allE_app {Φ : STerm → STerm → Prop} {b f z : STerm} (h1 : SufEq b z → Φ f z)
    (h2 : AllE Φ b z) : AllE Φ b (.app f z) := fun g u h h' => by
  rcases sufEq_app_cases h with e | e
  · injection e with e1 e2
    subst e1 e2
    exact h1 h'
  · exact h2 g u e h'

theorem allE_s (Φ : STerm → STerm → Prop) : AllE Φ .s .s := fun g u h _ => by
  rcases h with h | h
  · cases h
  · cases h

theorem above_s {t : STerm} (h : t ≠ .s) : Above .s t := by
  rcases S_sufEq t with e | e
  · exact (h e.symm).elim
  · exact e

theorem allE_glue {Φ : STerm → STerm → Prop} {X t : STerm} (h : Above X t) (h1 : AllE Φ X t)
    (h2 : AllE Φ .s X) : AllE Φ .s t := fun g u hgu hu => by
  rcases sufEq_total hgu (Or.inr h) with e | e
  · exact h2 g u e hu
  · rcases e with e | e
    · subst e
      exact h2 g u (Or.inl rfl) hu
    · exact h1 g u hgu e.app_inv

section
variable {Φs : STerm → STerm → Prop} {Ds B : STerm → Prop}

theorem edgeP_edgeR (hΦ : EdgeP Φs) (hS : StageP Ds) (hB : Extras Ds (DSucc Ds B) B) :
    EdgeP (EdgeR Φs Ds (DSucc Ds B) B) where
  conv := by
    intro g u g' u' h hg hu
    rcases h with h | ⟨h1, h2, h3, h4⟩ | ⟨f, X, hs, ho⟩
    · exact Or.inl (hΦ.conv h hg hu)
    · refine Or.inr (Or.inl ⟨hS.down (cle_of_conv hg) h1, h2.conv hu, .down h3 (cle_of_conv hu), ?_⟩)
      rcases h4 with h4 | ⟨g0, h5, h6⟩
      · exact Or.inl (stable_conv h4 hg)
      · exact Or.inr ⟨g0, h5, h6.trans hg⟩
    · exact Or.inr (Or.inr ⟨f, X, hs, (orig_edgeP X f).conv ho hg hu⟩)
  split := by
    intro f z x y h hf
    rcases h with h | ⟨h1, h2, h3, h4⟩ | ⟨g, X, hs, ho⟩
    · exact (hΦ.split h hf).imp Or.inl Or.inl
    · rcases h4 with h4 | ⟨g0, h5, h6⟩
      · exact (h4 x y hf).elim
      obtain ⟨-, h7⟩ := hB g0 h5
      rcases h7 with h7 | ⟨a, b, hab, hb, hst⟩
      · exact (stable_conv h7 h6 x y hf).elim
      obtain ⟨a', b', h8, ha, hb'⟩ := heval_conv_bin h6 hab
      obtain ⟨rfl, rfl⟩ := heval_bin_inj h8 hf
      refine ⟨Or.inr (Or.inl ⟨hS.down (head_lt hf).le h1, h2, h3, Or.inr ⟨b, hb, hb'⟩⟩),
        Or.inr (Or.inr ⟨.app a z, .app b z, hst z h2 h3, ?_⟩)⟩
      exact ⟨.app b z, .app a z, .nil, Prec.refl' (conv_appL ha), conv_appL hb'⟩
    · exact ((orig_edgeP X g).split ho hf).imp (fun h => Or.inr (Or.inr ⟨g, X, hs, h⟩))
        (fun h => Or.inr (Or.inr ⟨g, X, hs, h⟩))

theorem path_down {Φ : STerm → STerm → Prop} (hP : EdgeP Φ) {t u : STerm}
    (ht : ∃ t', Conv t t' ∧ AllE Φ .s t') (hu : CLe u t) : ∃ u', Conv u u' ∧ AllE Φ .s u' := by
  obtain ⟨t', htt', hA⟩ := ht
  by_cases hus : Conv u .s
  · exact ⟨.s, hus, allE_s Φ⟩
  have hSu : CLt .s u := CLt_of_CLe_not_conv (S_le u) (fun e => hus e.symm)
  have hut' : CLe u t' := hu.conv_right htt'
  have ht's : t' ≠ .s := fun e => by
    subst e
    exact hus (CLe.antisymm hut' (S_le u))
  obtain ⟨b', T', hb', hT', -, hA'⟩ := expose_inv hP (above_s ht's) hA hut' hSu
  rw [conv_s_iff.1 hb'] at hA'
  exact ⟨T', hT'.symm, hA'⟩

theorem path_DSucc (hΦ : EdgeP Φs) (hS : StageP Ds) (hB : Extras Ds (DSucc Ds B) B)
    (hP : ∀ t, Ds t → ∃ t', Conv t t' ∧ AllE Φs .s t') {T : STerm} (hT : DSucc Ds B T) :
    ∃ T', Conv T T' ∧ AllE (EdgeR Φs Ds (DSucc Ds B) B) .s T' := by
  have hE := edgeP_edgeR hΦ hS hB
  induction hT with
  | small h =>
    obtain ⟨t', h1, h2⟩ := hP _ h
    exact ⟨t', h1, h2.mono fun _ _ h => Or.inl h⟩
  | @light f z hz hDz hf hF ih =>
    obtain ⟨z', hzz', hA⟩ := ih
    refine ⟨.app f z', conv_appR hzz', allE_app (fun _ => Or.inr (Or.inl ⟨hf, hz.conv hzz',
      .down hDz (cle_of_conv hzz'), ?_⟩)) hA⟩
    rcases hF with h | h
    · exact Or.inl h
    · exact Or.inr ⟨f, h, .refl _⟩
  | @hist f X T hX hDX hDf h hT ihX _ =>
    have hXT : CLe X T := by obtain ⟨-, -, -, -, -, h0, -⟩ := hT; exact h0
    by_cases hc : Conv X T
    · exact path_down hE ihX (cle_of_conv hc)
    obtain ⟨x, t, hx, ht, hxt, hA⟩ := origin_path hT (CLt_of_CLe_not_conv hXT hc)
    obtain ⟨X', hXX', hAX⟩ := ihX
    obtain ⟨t', h1, h2, h3⟩ := replace_allE (orig_edgeP X f) hxt hA (hx.trans hXX')
    refine ⟨t', ht.symm.trans h2, allE_glue h1 (h3.mono fun g u ho => ?_) hAX⟩
    exact Or.inr (Or.inr ⟨f, X, ⟨hX, hDX, hDf, h⟩, ho⟩)
  | down _ hu ih => exact path_down hE ih hu

end

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def Φ0 : ℕ → STerm → STerm → Prop
  | 0 => fun _ _ => False
  | n + 1 => EdgeR (Φ0 n) (D0 n) (D0 (n + 1)) NoB

def Φω (g u : STerm) : Prop := ∃ n, Φ0 n g u

def Φ1 (B1 B2 : STerm → Prop) : ℕ → STerm → STerm → Prop
  | 0 => Φω
  | 1 => EdgeR Φω Dω (D1 B1 B2 1) B1
  | 2 => EdgeR (Φ1 B1 B2 1) (D1 B1 B2 1) (D1 B1 B2 2) B2
  | n + 3 => EdgeR (Φ1 B1 B2 (n + 2)) (D1 B1 B2 (n + 2)) (D1 B1 B2 (n + 3)) NoB

theorem edgeP_false : EdgeP (fun _ _ : STerm => False) where
  conv := fun h _ _ => h
  split := fun h _ => h.elim

theorem edgeP_Φ0 : ∀ n, EdgeP (Φ0 n)
  | 0 => edgeP_false
  | n + 1 => edgeP_edgeR (edgeP_Φ0 n) (stageP_D0 n) extras_NoB

theorem edgeP_Φω : EdgeP Φω where
  conv := fun ⟨n, h⟩ hg hu => ⟨n, (edgeP_Φ0 n).conv h hg hu⟩
  split := fun ⟨n, h⟩ hf => by
    obtain ⟨h1, h2⟩ := (edgeP_Φ0 n).split h hf
    exact ⟨⟨n, h1⟩, ⟨n, h2⟩⟩

theorem path_S {Φ : STerm → STerm → Prop} {t : STerm} (h : Conv t .s) :
    ∃ t', Conv t t' ∧ AllE Φ .s t' := ⟨.s, h, allE_s Φ⟩

theorem path_D0 : ∀ n {t : STerm}, D0 n t → ∃ t', Conv t t' ∧ AllE (Φ0 n) .s t'
  | 0, _, h => path_S h
  | n + 1, _, h => path_DSucc (edgeP_Φ0 n) (stageP_D0 n) extras_NoB (fun _ ht => path_D0 n ht) h

theorem path_Dω {t : STerm} (h : Dω t) : ∃ t', Conv t t' ∧ AllE Φω .s t' := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨t', h1, h2⟩ := path_D0 n hn
  exact ⟨t', h1, h2.mono fun _ _ h => ⟨n, h⟩⟩

section
variable {B1 B2 : STerm → Prop}

theorem edgeP_Φ1 (hE : ExtrasOK B1 B2) : ∀ n, EdgeP (Φ1 B1 B2 n)
  | 0 => edgeP_Φω
  | 1 => edgeP_edgeR edgeP_Φω stageP_Dω hE.e1
  | 2 => edgeP_edgeR (edgeP_Φ1 hE 1) (stageP_D1 hE 1) hE.e2
  | n + 3 => edgeP_edgeR (edgeP_Φ1 hE (n + 2)) (stageP_D1 hE (n + 2)) extras_NoB

theorem path_D1 (hE : ExtrasOK B1 B2) :
    ∀ n {t : STerm}, D1 B1 B2 n t → ∃ t', Conv t t' ∧ AllE (Φ1 B1 B2 n) .s t'
  | 0, _, h => path_Dω h
  | 1, _, h => path_DSucc edgeP_Φω stageP_Dω hE.e1 (fun _ ht => path_Dω ht) h
  | 2, _, h => path_DSucc (edgeP_Φ1 hE 1) (stageP_D1 hE 1) hE.e2 (fun _ ht => path_D1 hE 1 ht) h
  | n + 3, _, h => path_DSucc (edgeP_Φ1 hE (n + 2)) (stageP_D1 hE (n + 2)) extras_NoB
      (fun _ ht => path_D1 hE (n + 2) ht) h

end

theorem edgeR_read {Φs : STerm → STerm → Prop} {Ds Dr B : STerm → Prop} {g u : STerm}
    (hc : ∀ {g u : STerm}, Φs g u → Ds g) (h : EdgeR Φs Ds Dr B g u) :
    Ds g ∨ ∃ f X, StartE Ds Dr f X ∧ Orig X f g u := by
  rcases h with h | ⟨h, -⟩ | h
  · exact Or.inl (hc h)
  · exact Or.inl h
  · exact Or.inr h

theorem coef_orig {Ds B : STerm → Prop} (hS : StageP Ds) (hB : Extras Ds (DSucc Ds B) B)
    {f X g u : STerm} (hs : StartE Ds (DSucc Ds B) f X) (ho : Orig X f g u) : DSucc Ds B g := by
  obtain ⟨Z, F, hh, hg, -⟩ := ho
  have hIX := iun_DSucc hS hB hs.2.1
  have hIf := iun_DSucc hS hB hs.2.2.1
  exact .down (hist_inv (filtHyp hS) hs hIX hIf hh).2.1 (prec_le hg)

theorem coef_edgeR {Φs : STerm → STerm → Prop} {Ds B : STerm → Prop} (hS : StageP Ds)
    (hB : Extras Ds (DSucc Ds B) B) (hc : ∀ {g u : STerm}, Φs g u → Ds g) {g u : STerm}
    (h : EdgeR Φs Ds (DSucc Ds B) B g u) : DSucc Ds B g := by
  rcases h with h | ⟨h, -⟩ | ⟨f, X, hs, ho⟩
  · exact .small (hc h)
  · exact .small h
  · exact coef_orig hS hB hs ho

theorem coef_D0 : ∀ n {g u : STerm}, Φ0 n g u → D0 n g
  | 0, _, _, h => h.elim
  | n + 1, _, _, h => coef_edgeR (stageP_D0 n) extras_NoB (fun h' => coef_D0 n h') h

theorem coef_Dω {g u : STerm} (h : Φω g u) : Dω g := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, coef_D0 n hn⟩

theorem coef_D1 {B1 B2 : STerm → Prop} (hE : ExtrasOK B1 B2) :
    ∀ n {g u : STerm}, Φ1 B1 B2 n g u → D1 B1 B2 n g
  | 0, _, _, h => coef_Dω h
  | 1, _, _, h => coef_edgeR stageP_Dω hE.e1 (fun h' => coef_Dω h') h
  | 2, _, _, h => coef_edgeR (stageP_D1 hE 1) hE.e2 (fun h' => coef_D1 hE 1 h') h
  | n + 3, _, _, h => coef_edgeR (stageP_D1 hE (n + 2)) extras_NoB (fun h' => coef_D1 hE (n + 2) h') h

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def InA (Y z : STerm) : Prop := CLt z Y ∧ ∃ h, CLe Y (.app h z)

def AFin (Y u t : STerm) : Prop :=
  ∃ L : List STerm, ∀ z, CLe u z → CLt z t → InA Y z → ∃ z' ∈ L, Conv z z'

theorem AFin.conv {Y u t t' : STerm} (h : AFin Y u t) (ht : Conv t t') : AFin Y u t' := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun z h1 h2 h3 => hL z h1 (h2.trans_le ((CLe.refl t').conv_right ht.symm)) h3⟩

theorem AFin.split {Y u w t : STerm} (hwt : CLe w t) (h1 : AFin Y u w) (h2 : AFin Y w t) :
    AFin Y u t := by
  obtain ⟨L1, hL1⟩ := h1
  obtain ⟨L2, hL2⟩ := h2
  refine ⟨L1 ++ L2, fun z hz1 hz2 hz3 => ?_⟩
  by_cases h : CLt z w
  · obtain ⟨z', hm, hc⟩ := hL1 z hz1 h hz3
    exact ⟨z', List.mem_append_left _ hm, hc⟩
  · have hwz : CLe w z := by
      rcases CLe.total hz2.le hwt with h' | h'
      · by_cases e : Conv z w
        · exact (CLe.refl w).conv_right e.symm
        · exact (h (CLt_of_CLe_not_conv h' e)).elim
      · exact h'
    obtain ⟨z', hm, hc⟩ := hL2 z hwz hz2 hz3
    exact ⟨z', List.mem_append_right _ hm, hc⟩

theorem AFin.single {Y u t : STerm} (h : ∀ z, CLt u z → CLt z t → InA Y z → False) :
    AFin Y u t :=
  ⟨[u], fun z h1 h2 h3 => by
    by_cases e : Conv u z
    · exact ⟨u, List.mem_singleton_self _, e.symm⟩
    · exact (h z (CLt_of_CLe_not_conv h1 e) h2 h3).elim⟩

theorem afin_refl (Y u : STerm) : AFin Y u u :=
  ⟨[], fun _ h1 h2 _ => (CLt.irrefl _ (h2.trans_le h1)).elim⟩

theorem afin_stable {Y f u : STerm} (hf : Stable f) : AFin Y u (.app f u) :=
  AFin.single fun _ h1 h2 _ =>
    CLt.irrefl _ (h2.trans_le ((CLe.refl _).conv_right (stable_no_interior hf h1 h2.le).symm))

theorem ray_inf_cuts {k : ℕ} {f p : STerm} (hk : RayN k f p) (c : ℕ → STerm)
    (hc1 : ∀ j, CLe p (c j)) (hc2 : ∀ j, CLe (c j) f) (hlt : ∀ i j, i < j → CLt (c j) (c i)) :
    False := by
  have hv : ∀ j, ∃ i, i ≤ k ∧ ∃ u, RayN i f u ∧ Conv u (c j) := by
    intro j
    obtain ⟨i, u, hi, hu, hcu⟩ := ray_visits k hk (hc1 j) (hc2 j)
    exact ⟨i, hi, u, hu, hcu⟩
  choose g hg using hv
  obtain ⟨a, -, b, -, hab, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (k + 2)) (t := Finset.range (k + 1)) (by simp) (f := g)
    (fun j _ => by simpa using Nat.lt_succ_of_le (hg j).1)
  obtain ⟨-, ua, hua, hca⟩ := hg a
  obtain ⟨-, ub, hub, hcb⟩ := hg b
  rw [he] at hua
  rw [RayN.det hua hub] at hca
  have hcc := hca.symm.trans hcb
  rcases lt_or_gt_of_ne hab with h | h
  · exact CLt.irrefl _ ((hlt a b h).trans_le ((CLe.refl _).conv_right hcc))
  · exact CLt.irrefl _ ((hlt b a h).trans_le ((CLe.refl _).conv_right hcc.symm))

theorem rayConv_Sb {b e : STerm} (h : RayConv (.app .s b) e) : Conv e (.app .s b) := by
  obtain ⟨k, p0, hk, hc⟩ := h
  cases k with
  | zero =>
    have e : STerm.app .s b = p0 := hk
    subst e
    exact hc.symm
  | succ k =>
    obtain ⟨y, hy, -⟩ := hk
    exact (not_rayStep_Sb b y hy).elim

theorem RayConv.conv' {f e e' : STerm} (h : RayConv f e) (hc : Conv e e') : RayConv f e' := by
  obtain ⟨k, p, hk, hp⟩ := h
  exact ⟨k, p, hk, hp.trans hc⟩

theorem RayConv.of_reach {f e : STerm} (h : RayReach f e) : RayConv f e := by
  obtain ⟨k, hk⟩ := rayReach_iff.1 h
  exact ⟨k, e, hk, .refl _⟩

theorem no_meet_Sb {b r m : STerm} (h1 : CLt r m) (h2 : CLe m (.app b r))
    (h3 : CLe m (.app (.app .s b) r)) : False := by
  obtain ⟨e, hb, hs, -⟩ := fact2 h1 h2 h3
  have hle : CLe (.app .s b) b := hb.le.conv_left (rayConv_Sb hs)
  exact CLt.irrefl _ ((clt_app .s b).trans_le hle)

theorem RayFin.of_rayN {f p : STerm} {k : ℕ} (hf : RayFin f) (hk : RayN k f p) : RayFin p := by
  obtain ⟨n, u, hn, hu⟩ := hf
  rcases Nat.lt_or_ge n k with h | h
  swap
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨p', h1, h2⟩ := RayN.split hn
    rw [RayN.det h1 hk] at h2
    exact ⟨d, u, h2, hu⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    obtain ⟨u', h1, h2⟩ := RayN.split (k := n) (l := d + 1) (by rwa [Nat.add_assoc] at hk)
    rw [RayN.det h1 hn] at h2
    obtain ⟨y, hy, -⟩ := h2
    exact (hu ⟨y, hy⟩).elim

theorem rayFin_G : ∀ j, RayFin (G j)
  | 0 => ⟨1, T2, ⟨T2, ⟨T2, heval_G_zero⟩, rfl⟩, fun ⟨y, x, h⟩ => stable_Sb .s x y h⟩
  | j + 1 => by
    obtain ⟨k, u, hk, hu⟩ := rayFin_G j
    exact ⟨k + 1, u, ⟨G j, ⟨.s, heval_G_succ j⟩, hk⟩, hu⟩

theorem not_meet_GZ {l : ℕ} {s : ℕ × ℕ} {e : STerm} (h1 : RayConv (G l) e)
    (h2 : RayConv (Zs s) e) : False := by
  obtain ⟨k, p, hk, hp⟩ := h1
  obtain ⟨k', q, hk', hq⟩ := h2
  have hfin : RayFin p := (rayFin_G l).of_rayN hk
  rw [RayN.det hk' (rayN_Zs k' s)] at hq
  exact not_rayFin_Zs _ ((clock_BT (conv_BT (hp.trans hq.symm))).1.1 hfin)

theorem pair_lower {r z : STerm} (s : ℕ × ℕ) (hrz : CLt r z) (hz : CLe z (.app (Zs s) r)) :
    ∃ j, CLe (.app (Zs (zstep^[j] s)) r) z := by
  obtain ⟨k, p, hk, hp⟩ := fact1 hrz hz
  rw [RayN.det hk (rayN_Zs k s)] at hp
  exact ⟨k, hp⟩

theorem pair_gap {Y r z : STerm} (s : ℕ × ℕ) (hY : CLe (.app (Zs s) r) Y) (hrz : CLt r z)
    (hzw : CLt z (.app (Zs (zstep s)) r)) (hA : InA Y z) : False := by
  obtain ⟨-, h, hh⟩ := hA
  have hc := conv_Zs_app s r
  have hU : CLe (.app (.app (G (zlab s)) r) (.app (Zs (zstep s)) r)) Y := hY.conv_left hc
  have hwY : CLt (.app (Zs (zstep s)) r) Y := (clt_app _ _).trans_le hU
  obtain ⟨d, v, hzv, hvw, hdv⟩ := fact1b hzw (hwY.trans_le hh)
  have hU' := hU.trans hh
  have key : ∃ e, RayConv (.app d v) e ∧ RayConv (.app (G (zlab s)) r) e := by
    rcases CLe.total hdv hU' with h' | h'
    · obtain ⟨e, h1, h2, -⟩ := fact2 (clt_app _ _) (CLe.refl _) h'
      exact ⟨e, h1, h2⟩
    · obtain ⟨e, h1, h2, -⟩ := fact2 (clt_app _ _) h' (CLe.refl _)
      exact ⟨e, h1, h2⟩
  obtain ⟨e, he1, he2⟩ := key
  have hrv : CLt r v := hrz.trans_le hzv
  have hvd : CLe v (.app d v) := (clt_app d v).le
  have hed : CLe e (.app d v) := he1.le
  have hrd : CLe r (.app d v) := hrv.le.trans hvd
  by_cases hre : CLe e r
  · obtain ⟨j0, hj0⟩ := pair_lower (zstep s) hrz hzw.le
    obtain ⟨k, p0, hk, hp0⟩ := he1
    exact ray_inf_cuts hk (fun j => .app (Zs (zstep^[j] (zstep^[j0] (zstep s)))) r)
      (fun j => ((CLe.refl p0).conv_right hp0).trans (hre.trans (clt_app _ r).le))
      (fun j => (Zs_le r _ j).trans (hj0.trans (hzv.trans hvd)))
      (fun i j hij => Zs_lt' r _ hij)
  · have hre' : CLt r e := by
      rcases CLe.total hed hrd with h' | h'
      · exact (hre h').elim
      · exact CLt_of_CLe_not_conv h' (fun hc => hre ((CLe.refl e).conv_right hc.symm))
    have hmeet : ∀ m, CLt r m → CLe m (.app (G (zlab s)) r) → CLe m (.app (Zs (zstep s)) r) →
        False := fun m h1 h2 h3 => by
      obtain ⟨e', h4, h5, -⟩ := fact2 h1 h2 h3
      exact not_meet_GZ h4 h5
    rcases CLe.total hed hvd with h' | h'
    · exact hmeet e hre' he2.le (h'.trans hvw.le)
    · exact hmeet v hrv (h'.trans he2.le) hvw.le

theorem afin_pair {Y r : STerm} (s : ℕ × ℕ) (hY : CLe (.app (Zs s) r) Y)
    (hup : AFin Y (.app (Zs (zstep s)) r)
      (.app (.app (G (zlab s)) r) (.app (Zs (zstep s)) r))) :
    AFin Y r (.app (Zs s) r) := by
  have hgap : AFin Y r (.app (Zs (zstep s)) r) :=
    AFin.single fun z hrz hzw hA => pair_gap s hY hrz hzw hA
  exact (AFin.split (clt_app _ _).le hgap hup).conv (conv_Zs_app s r).symm

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem inP_app_ray {y b : STerm} (hy : InP y) (t : STerm) :
    RayReach y (.app .s b) → RayReach (.app y t) (.app (.app .s b) t) := by
  induction hy with
  | un c =>
    intro hr
    rcases ReflTransGen.cases_head hr with h | ⟨c', hs, -⟩
    · cases h; exact .refl
    · exact (not_rayStep_Sb c c' hs).elim
  | @up f p hf hp ih =>
    intro hr
    rcases ReflTransGen.cases_head hr with h | ⟨c', ⟨x, hx⟩, hcs⟩
    · subst h; exact (stable_Sb b .s p hf).elim
    · obtain ⟨-, e⟩ := heval_bin_inj hx hf
      subst e
      exact .head ⟨t, .jump hf (heval_lit t (.app c' t))⟩ (ih hcs)

theorem qseq_le2 (a c : STerm) : ∀ k, CLe (qseq a c 2) (qseq a c (k + 2))
  | 0 => CLe.refl _
  | k + 1 => (qseq_le2 a c k).trans (clt_app (qseq a c (k + 1)) (qseq a c (k + 2))).le

theorem wide_app2 {p x : STerm} (hx : ¬ IsTower x) : ¬ IsTower (.app p x) :=
  fun h => hx (app_isTower h)

theorem inP_of_ray_dull {r : STerm} (hr : ¬ IsTower r) (hd : ¬ Ready r) :
    ∀ (n : ℕ) (b p : STerm), RayN n (.app b r) p → Conv p r → InP b := by
  intro n
  induction n with
  | zero =>
    intro b p hn hp
    have e : STerm.app b r = p := hn
    subst e
    exact (CLt.irrefl _ ((clt_app b r).trans_le ((CLe.refl _).conv_right hp))).elim
  | succ n ih =>
    intro b p hn hp
    obtain ⟨y, ⟨x, hx⟩, hy⟩ := hn
    rcases ready_of_has_head hr hx with rfl | ⟨c, rfl⟩ | ⟨k, c, hk⟩
    · exact (stable_Sb r x y hx).elim
    · exact .un c
    · have hh := heval_tower_app (v := r) hk
      obtain ⟨-, e⟩ := heval_bin_inj hx hh
      subst e
      cases k with
      | zero => exact .up hk (ih c p hy hp)
      | succ k =>
        exfalso
        have hq2 : CLe (qseq r (.app c r) 2) (qseq r (.app c r) (k + 2)) := qseq_le2 _ _ k
        have hHL : HL (qseq r (.app c r) 2) := hl_of_dull hd (wide_app2 hr)
        have hrq : CLt r (qseq r (.app c r) 2) := (clt_app c r).trans_le (clt_app r (.app c r)).le
        have hpq : CLe p (qseq r (.app c r) 2) := ((CLe.refl p).conv_right hp).trans hrq.le
        obtain ⟨j, u, hj, hu, huq⟩ := ray_visits n hy hpq hq2
        rcases Nat.lt_or_ge j n with hjn | hjn
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjn
          obtain ⟨u', h1, h2⟩ := RayN.split (k := j) (l := d + 1) (by rwa [Nat.add_assoc] at hy)
          rw [RayN.det h1 hu] at h2
          obtain ⟨y', ⟨x', hx'⟩, -⟩ := h2
          obtain ⟨W, hW, -⟩ := heval_conv huq hx'
          exact hHL ⟨W, hW⟩
        · have e : j = n := le_antisymm hj hjn
          subst e
          rw [RayN.det hu hy] at huq
          exact CLt.irrefl _ (hrq.trans_le ((CLe.refl _).conv_right (huq.symm.trans hp)))

theorem acc_ustep (x : STerm) : Acc UStep x := by
  obtain ⟨p, hp, hc⟩ := forestC x
  exact acc_bt (pres_acc hp) (conv_BT hc)

theorem stable_tower : ∀ k, Stable (tower k)
  | 0 => fun x y h => by cases h
  | k + 1 => stable_Sb (tower k)

theorem reach_stable {t u : STerm} (ht : Stable t) (h : RayReach t u) : t = u := by
  rcases ReflTransGen.cases_head h with h | ⟨c, ⟨x, hx⟩, -⟩
  · exact h
  · exact (ht x c hx).elim

theorem adjacent (b : STerm) : Acc UStep b → ∀ {r w H : STerm}, ¬ IsTower r → ¬ IsTower w →
    ¬ Ready w → (¬ Ready r ∨ IsTower b) → CLe (.app (.app b r) w) H →
    CLe (.app (.app (.app .s b) r) w) H → False := by
  intro hacc
  induction hacc with
  | intro b _ ih =>
  intro r w H hr hw hwd hor h1 h2
  have key : ∃ e, RayConv (.app b r) e ∧ RayConv (.app (.app .s b) r) e := by
    rcases CLe.total h1 h2 with h' | h'
    · obtain ⟨e, e1, e2, -⟩ := fact2 (clt_app _ _) (CLe.refl _) h'
      exact ⟨e, e1, e2⟩
    · obtain ⟨e, e1, e2, -⟩ := fact2 (clt_app _ _) h' (CLe.refl _)
      exact ⟨e, e1, e2⟩
  obtain ⟨e, he1, he2⟩ := key
  have hbr : RayConv (.app b r) r := by
    obtain ⟨k, p0, hk, hc⟩ := he2
    cases k with
    | zero =>
      have e0 : STerm.app (.app .s b) r = p0 := hk
      subst e0
      have h3 : CLe (.app (.app .s b) r) (.app b r) := (he1.conv' hc.symm).le
      exact (no_meet_Sb (clt_app _ r) h3 (CLe.refl _)).elim
    | succ k =>
      obtain ⟨y, hy, hk'⟩ := hk
      rw [rayStep_det hy ⟨b, heval_lit b r⟩] at hk'
      have her : CLe e r := RayConv.le ⟨k, p0, hk', hc⟩
      exact ray_between he1 her (clt_app b r).le
  have hP : InP b := by
    rcases hor with hd | ⟨k, rfl⟩
    · obtain ⟨n, p, hn, hp⟩ := hbr
      exact inP_of_ray_dull hr hd n b p hn hp
    · cases k with
      | zero =>
        have := rayConv_Sb hbr
        exact (CLt.irrefl _ ((clt_app .s r).trans_le ((CLe.refl _).conv_right this.symm))).elim
      | succ k => exact .un (tower k)
  obtain ⟨c, hc⟩ := hP.reach_unary
  have k1 : CLe (.app (.app c w) (.app r w)) H := by
    have := ray_le_app (RayConv.of_reach (inP_app_ray hP r hc)) w
    exact (this.trans h1).conv_left (.step (.redex _ _ _))
  have k2 : CLe (.app (.app (.app .s c) w) (.app r w)) H := by
    have := ray_le_app (RayConv.of_reach (inP_app_ray hP w hc)) (.app r w)
    exact this.trans (h2.conv_left (.step (.redex _ _ _)))
  exact ih c hc hw (wide_app2 hw) (dull_of_wide2 hr hw) (Or.inl hwd) k1 k2

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem conv_bin {f x y t : STerm} (hf : HEval f (.app (.app .s x) y)) :
    Conv (.app f t) (.app (.app x t) (.app y t)) :=
  (conv_appL (conv_of_reflTransGen hf.redStar)).trans (.step (.redex _ _ _))

theorem afin_P {Y y : STerm} (hy : InP y) (u : STerm) : AFin Y u (.app y u) := by
  induction hy with
  | un c => exact afin_stable (stable_Sb c)
  | @up f p hf hp ih =>
    exact (AFin.split (clt_app _ _).le ih (afin_stable (stable_Sb u))).conv (conv_bin hf).symm

theorem afin_desc {Y g v : STerm}
    (hside : ∀ a c, RayReach c g → CLe (.app (.app a v) (.app c v)) Y →
      AFin Y (.app c v) (.app (.app a v) (.app c v))) :
    ∀ {t : STerm}, RayReach t g → CLe (.app t v) Y → AFin Y (.app g v) (.app t v) := by
  intro t ht
  induction ht using ReflTransGen.head_induction_on with
  | refl => intro _; exact afin_refl _ _
  | @head t1 c hs hr ih =>
    intro hY
    obtain ⟨a, ha⟩ := hs
    have hc : Conv (.app t1 v) (.app (.app a v) (.app c v)) := conv_bin ha
    have hY' : CLe (.app (.app a v) (.app c v)) Y := hY.conv_left hc
    exact (AFin.split (clt_app _ _).le (ih ((clt_app _ _).le.trans hY'))
      (hside a c hr hY')).conv hc.symm

theorem ret_once {Y f x y u : STerm} (hf : HEval f (.app (.app .s x) y)) (hx : InP x)
    (hy : InP y) (hu : RayReach u f)
    (hside : ∀ a c v, RayReach c f → RayReach v f → CLe (.app (.app a v) (.app c v)) Y →
      AFin Y (.app c v) (.app (.app a v) (.app c v)))
    (hY : CLe (.app f u) Y) (hnext : AFin Y (.app y u) (.app f (.app y u))) :
    AFin Y u (.app f u) := by
  have hc : Conv (.app f u) (.app (.app x u) (.app y u)) := conv_bin hf
  have hY' : CLe (.app (.app x u) (.app y u)) Y := hY.conv_left hc
  have hxu : RayReach (.app x u) f := (hx.app_reach u).trans hu
  have hyu : RayReach (.app y u) f := (hy.app_reach u).trans hu
  have h2 : AFin Y (.app f (.app y u)) (.app (.app x u) (.app y u)) :=
    afin_desc (fun a c hc hY => hside a c _ hc hyu hY) hxu hY'
  have h3 : CLe (.app f (.app y u)) (.app (.app x u) (.app y u)) :=
    ray_le_app (RayConv.of_reach hxu) _
  have h4 := AFin.split h3 hnext h2
  exact (AFin.split (clt_app _ _).le (afin_P hy u) h4).conv hc.symm

theorem wide_of_reach_marked {t f : STerm} (hm : Marked f) (ht : RayReach t f) : ¬ IsTower t := by
  rintro ⟨k, rfl⟩
  have e := reach_stable (stable_tower k) ht
  obtain ⟨x', y', hh, -⟩ := hm
  rw [← e] at hh
  exact stable_tower k x' y' hh

theorem ret_gap {Y f x y u z : STerm} (hf : HEval f (.app (.app .s x) y)) (hx : InP x)
    (hy : InP y) (hu : RayReach u f) (hY : CLe (.app f u) Y)
    (h1 : CLt (.app y (.app y u)) z) (h2 : CLt z (.app f (.app y (.app y u)))) (hA : InA Y z) :
    False := by
  have hm : Marked f := ⟨x, y, hf, hx, hy⟩
  obtain ⟨b, hyb⟩ := hy.reach_unary
  have hv1 : RayReach (.app y u) f := (hy.app_reach u).trans hu
  have hr : RayReach (.app y (.app y u)) f := (hy.app_reach _).trans hv1
  have hrw : ¬ IsTower (.app y (.app y u)) := wide_of_reach_marked hm hr
  have huw : ¬ IsTower u := wide_of_reach_marked hm hu
  have hv1w : ¬ IsTower (.app y u) := wide_of_reach_marked hm hv1
  have hww : ¬ IsTower (.app u (.app y (.app y u))) := wide_app hrw
  have hwd : ¬ Ready (.app u (.app y (.app y u))) := dull_of_wide2 huw hrw
  have hor : ¬ Ready (.app y (.app y u)) ∨ IsTower b := by
    by_cases hyt : IsTower y
    · obtain ⟨k, hk⟩ := hyt
      rw [hk] at hyb
      have e := reach_stable (stable_tower k) hyb
      cases k with
      | zero =>
        have e' : STerm.s = .app .s b := e
        cases e'
      | succ k =>
        have e' : STerm.app .s (tower k) = .app .s b := e
        cases e'
        exact Or.inr ⟨k, rfl⟩
    · exact Or.inl (dull_of_wide2 hyt hv1w)
  have F1 : CLe (.app f (.app y (.app y u))) (.app u (.app y (.app y u))) :=
    ray_le_app (RayConv.of_reach hu) _
  have F2 : CLe (.app (.app b (.app y (.app y u))) (.app u (.app y (.app y u))))
      (.app (.app y u) (.app y (.app y u))) :=
    (ray_le_app (RayConv.of_reach (inP_app_ray hy u hyb)) _).conv_left (.step (.redex _ _ _))
  have F3 : CLe (.app (.app y u) (.app y (.app y u))) (.app f (.app y u)) :=
    (ray_le_app (RayConv.of_reach (hx.app_reach (.app y u))) _).conv_right (conv_bin hf).symm
  have F4 : CLe (.app f (.app y u)) (.app f u) :=
    (ray_le_app (RayConv.of_reach ((hx.app_reach u).trans hu)) _).conv_right (conv_bin hf).symm
  have hbwY := F2.trans (F3.trans (F4.trans hY))
  obtain ⟨-, h, hh⟩ := hA
  have hSbfr : CLe (.app (.app .s b) (.app y (.app y u))) (.app f (.app y (.app y u))) :=
    (RayConv.of_reach (inP_app_ray hy _ hyb)).le.trans
      ((clt_app _ _).le.conv_right (conv_bin hf).symm)
  have hSbz := adj hSbfr h2.le h1
  have hzw := h2.trans_le F1
  have hwb : CLt (.app u (.app y (.app y u)))
      (.app (.app b (.app y (.app y u))) (.app u (.app y (.app y u)))) := clt_app _ _
  obtain ⟨d, v, hzv, -, hdv⟩ := fact1b hzw ((hwb.trans_le hbwY).trans_le hh)
  have hbh := hbwY.trans hh
  have key : ∃ e, RayConv (.app d v) e ∧ RayConv (.app b (.app y (.app y u))) e := by
    rcases CLe.total hdv hbh with h' | h'
    · obtain ⟨e, e1, e2, -⟩ := fact2 (clt_app _ _) (CLe.refl _) h'
      exact ⟨e, e1, e2⟩
    · obtain ⟨e, e1, e2, -⟩ := fact2 (clt_app _ _) h' (CLe.refl _)
      exact ⟨e, e1, e2⟩
  obtain ⟨e, he1, he2⟩ := key
  have hvd : CLe v (.app d v) := (clt_app d v).le
  have hSbd := hSbz.trans (hzv.trans hvd)
  have hrS : CLt (.app y (.app y u)) (.app (.app .s b) (.app y (.app y u))) := clt_app _ _
  by_cases her : CLe e (.app y (.app y u))
  · have hray := ray_between he1 (her.trans hrS.le) hSbd
    exact adjacent b (acc_ustep b) hrw hww hwd hor hbh ((ray_le_app hray _).trans hdv)
  · have hre : CLt (.app y (.app y u)) e := by
      rcases CLe.total he1.le (hrS.le.trans hSbd) with h' | h'
      · exact (her h').elim
      · exact CLt_of_CLe_not_conv h' (fun hc => her ((CLe.refl e).conv_right hc.symm))
    rcases CLe.total he1.le hSbd with h' | h'
    · exact no_meet_Sb hre he2.le h'
    · exact no_meet_Sb hrS (h'.trans he2.le) (CLe.refl _)

theorem afin_ret {Y f x y u : STerm} (hf : HEval f (.app (.app .s x) y)) (hx : InP x)
    (hy : InP y) (hu : RayReach u f)
    (hside : ∀ a c v, RayReach c f → RayReach v f → CLe (.app (.app a v) (.app c v)) Y →
      AFin Y (.app c v) (.app (.app a v) (.app c v)))
    (hY : CLe (.app f u) Y) : AFin Y u (.app f u) := by
  have hv1 : RayReach (.app y u) f := (hy.app_reach u).trans hu
  have F4 : CLe (.app f (.app y u)) (.app f u) :=
    (ray_le_app (RayConv.of_reach ((hx.app_reach u).trans hu)) _).conv_right (conv_bin hf).symm
  have hgap : AFin Y (.app y (.app y u)) (.app f (.app y (.app y u))) :=
    AFin.single fun z h1 h2 hA => ret_gap hf hx hy hu hY h1 h2 hA
  exact ret_once hf hx hy hu hside hY (ret_once hf hx hy hv1 hside (F4.trans hY) hgap)

def EdgeOK (Y : STerm) (e : Edge) : Prop := CLe (.app e.1 e.2) Y → AFin Y e.2 (.app e.1 e.2)

theorem expOK {Y : STerm} {t : SpTree} {e : Edge} {P : List Edge} (h : Exp t e P) :
    (∀ e' ∈ P, EdgeOK Y e') → EdgeOK Y e := by
  induction h with
  | leaf e => intro hl; exact hl e (List.mem_singleton_self _)
  | @node l r f z x y P Q hf _ _ ihr ihl =>
    intro hl hY
    have hc : Conv (.app f z) (.app (.app x z) (.app y z)) := conv_bin hf
    have hY' : CLe (.app (.app x z) (.app y z)) Y := hY.conv_left hc
    have h1 := ihr (fun e' he' => hl e' (List.mem_append_left _ he')) hY'
    have h2 := ihl (fun e' he' => hl e' (List.mem_append_right _ he'))
      ((clt_app _ _).le.trans hY')
    exact (AFin.split (clt_app _ _).le h2 h1).conv hc.symm

theorem leafOK (Y : STerm) : ∀ n, ∀ e : Edge, Leaf e → grade e = n → EdgeOK Y e := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e hl hg
  have IH : ∀ {t : SpTree} {P : List Edge} {e' : Edge}, Exp t e' P →
      (∀ e'' ∈ P, Leaf e'' ∧ grade e'' < n) → EdgeOK Y e' :=
    fun hE hP => expOK hE (fun e'' he'' => ih _ (hP e'' he'').2 e'' (hP e'' he'').1 rfl)
  obtain ⟨f, u⟩ := e
  rcases hl with hs | ⟨m, k, hp⟩ | hr
  · intro _; exact afin_stable hs
  · intro hY
    have hp' : f = Z m k := hp
    subst hp'
    have hgr : grade (Z m k, u) = pg u := grade_pair ⟨m, k, rfl⟩
    obtain ⟨t, P, hE, hP⟩ := pairUp u (zlab (m, k)) (zstep (m, k)).1 (zstep (m, k)).2
    have hup := IH hE (fun e'' he'' => ⟨(hP e'' he'').1,
      (hP e'' he'').2.trans_eq (hgr.symm.trans hg)⟩)
    exact afin_pair (m, k) hY (hup (hY.conv_left (conv_Zs_app (m, k) u)))
  · intro hY
    obtain ⟨⟨x, y, hf, hx, hy⟩, hu⟩ := hr
    have hgr : grade (f, u) = 4 := grade_ret ⟨⟨x, y, hf, hx, hy⟩, hu⟩
    have hint : Internal f := Marked.internal ⟨x, y, hf, hx, hy⟩
    refine afin_ret hf hx hy hu (fun a c v hc hv hY' => ?_) hY
    obtain ⟨t, P, hE, hP⟩ := side a c v (Internal.of_reach hc hint) (Internal.of_reach hv hint)
    exact IH hE (fun e'' he'' => ⟨(hP e'' he'').1,
      (hP e'' he'').2.trans_eq (hgr.symm.trans hg)⟩) hY'

theorem edgeOK_all (Y : STerm) (e : Edge) : EdgeOK Y e := by
  obtain ⟨t, P, hE, hL⟩ := subdiv e
  exact expOK hE (fun e' he' => leafOK Y _ e' (hL e' he') rfl)

theorem afin_all (Y : STerm) : ∀ t, CLe t Y → AFin Y .s t
  | .s => fun _ => afin_refl _ _
  | .app f u => fun h =>
    AFin.split (clt_app f u).le (afin_all Y u ((clt_app f u).le.trans h)) (edgeOK_all Y (f, u) h)

theorem A_finite (Y : STerm) : ∃ L : List STerm, ∀ z, InA Y z → ∃ z' ∈ L, Conv z z' := by
  obtain ⟨L, hL⟩ := afin_all Y Y (CLe.refl Y)
  exact ⟨L, fun z hz => hL z (S_le z) hz.1 hz⟩

def ACov (L : List STerm) (Y X : STerm) : Prop := ∀ z, InA Y z → CLt X z → ∃ z' ∈ L, Conv z z'

noncomputable def acnt (Y X : STerm) : ℕ := by
  classical
  exact Nat.find (p := fun n => ∃ L : List STerm, L.length = n ∧ ACov L Y X)
    (by obtain ⟨L, hL⟩ := A_finite Y; exact ⟨_, L, rfl, fun z hz _ => hL z hz⟩)

theorem acnt_spec (Y X : STerm) : ∃ L : List STerm, L.length = acnt Y X ∧ ACov L Y X := by
  classical
  unfold acnt
  exact Nat.find_spec (p := fun n => ∃ L : List STerm, L.length = n ∧ ACov L Y X) _

theorem acnt_min {Y X : STerm} {L : List STerm} (h : ACov L Y X) : acnt Y X ≤ L.length := by
  classical
  unfold acnt
  exact Nat.find_min' (p := fun n => ∃ L : List STerm, L.length = n ∧ ACov L Y X) _ ⟨L, rfl, h⟩

theorem acnt_lt {Y X X' : STerm} (hA : InA Y X') (hXX : CLt X X') : acnt Y X' < acnt Y X := by
  classical
  obtain ⟨L, hl, hL⟩ := acnt_spec Y X
  obtain ⟨c', hm, hc⟩ := hL X' hA hXX
  have hcov : ACov (L.erase c') Y X' := by
    intro d hd hXd
    obtain ⟨d', hm', hd'⟩ := hL d hd (hXX.trans_le hXd.le)
    refine ⟨d', ?_, hd'⟩
    by_cases e : d' = c'
    · subst e
      have h1 : Conv d X' := hd'.trans hc.symm
      exact (CLt.irrefl _ (hXd.trans_le ((CLe.refl _).conv_right h1))).elim
    · exact (List.mem_erase_of_ne e).2 hm'
  have h1 := acnt_min hcov
  rw [List.length_erase_of_mem hm] at h1
  have : 0 < L.length := List.length_pos_of_mem hm
  omega

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem inM_self (X f : STerm) : InM X f (.app f X) :=
  ⟨X, f, f, .nil, Prec.refl' (.refl _), (clt_app f X).le, CLe.refl _⟩

theorem dsucc_heavy {Ds B : STerm → Prop} {f X : STerm} (hX : Heavy X) (hDX : DSucc Ds B X)
    (hf : Ds f) : DSucc Ds B (.app f X) :=
  .hist hX hDX (.small hf) (Or.inl hf) (inM_self X f)

theorem Dω_conv {t t' : STerm} (h : Dω t) (hc : Conv t t') : Dω t' :=
  stageP_Dω.down (cle_of_conv hc) h

theorem Dω_heavy {f X : STerm} (hf : Dω f) (hX : Dω X) (hh : Heavy X) : Dω (.app f X) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hX
  exact ⟨max n m + 1, dsucc_heavy hh (.small (D0_mono (le_max_right n m) hm))
    (D0_mono (le_max_left n m) hn)⟩

theorem Dω_stable {f z : STerm} (hf : Dω f) (hs : Stable f) (hz : Dω z) (hl : Light z) :
    Dω (.app f z) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hz
  exact ⟨max n m + 1, .light hl (.small (D0_mono (le_max_right n m) hm))
    (D0_mono (le_max_left n m) hn) (Or.inl hs)⟩

theorem Dω_stableL {f z : STerm} (hf : Dω f) (hs : Stable f) (hz : Dω z) : Dω (.app f z) := by
  by_cases hl : Light z
  · exact Dω_stable hf hs hz hl
  · exact Dω_heavy hf hz hl

theorem Dω_s : Dω .s := ⟨0, .refl _⟩

theorem nf_redStar' {a b : STerm} (h : NF a) (hr : RedStar a b) : a = b := by
  rcases ReflTransGen.cases_head hr with e | ⟨c, hc, -⟩
  · exact e
  · exact (h c hc).elim

theorem stable_of_nf_app {f z : STerm} (h : NF (.app f z)) : Stable f := by
  intro x y hf
  have hf' : NF f := fun b hb => h _ (Red.appL hb)
  have e := nf_redStar' hf' hf.redStar
  subst e
  exact h _ (.redex x y z)

theorem nf_Dω : ∀ t, NF t → Dω t
  | .s, _ => Dω_s
  | .app f z, h => by
    have hf : NF f := fun b hb => h _ (Red.appL hb)
    have hz : NF z := fun b hb => h _ (Red.appR hb)
    exact Dω_stableL (nf_Dω f hf) (stable_of_nf_app h) (nf_Dω z hz)

theorem stable_s : Stable .s := fun x y h => by cases h

theorem lightL_tw_wide (k : ℕ) (t : STerm) : ¬ IsTower (.app (.app .s (tower k)) t) := by
  rintro ⟨j, hj⟩
  cases j with
  | zero =>
    have e : STerm.app (.app .s (tower k)) t = .s := hj
    cases e
  | succ j =>
    have e : STerm.app (.app .s (tower k)) t = .app .s (tower j) := hj
    injection e with e1 _
    cases e1

theorem cold_Sz (z : STerm) : Cold (.app .s z) := fun h => by
  have := reach_stable (stable_Sb z) h
  cases this

theorem light_cold_prod {t : STerm} (ht : LightL t) (z : STerm) : Cold (.app t z) :=
  cold_up (cold_Sz z) (ray_le_app ht.warm z)

theorem heavy_of_cold {t : STerm} (h : Cold t) : Heavy t := fun hl => hl.not_cold h

theorem conv_redex (x y z : STerm) :
    Conv (.app (.app (.app .s x) y) z) (.app (.app x z) (.app y z)) := .step (.redex x y z)

theorem tower_app_Dω (k : ℕ) {z : STerm} (hz : Dω z) : Dω (.app (tower k) z) :=
  Dω_stableL (nf_Dω _ (nf_tower k)) (stable_tower k) hz

theorem light_prod {z : STerm} (hz : Dω z) : ∀ {t : STerm}, LightL t → Dω (.app t z)
  | _, .s => Dω_stableL Dω_s stable_s hz
  | _, .tw k ht =>
    Dω_conv (Dω_heavy (tower_app_Dω k hz) (light_prod hz ht)
      (heavy_of_cold (light_cold_prod ht z))) (conv_redex _ _ _).symm

theorem light_Dω {z : STerm} (h : Light z) : Dω z := by
  obtain ⟨z0, hz0, hc⟩ := h
  exact Dω_conv (nf_Dω _ hz0.nf) hc.symm

theorem chain_light {z : STerm} (hz : LightL z) : ∀ {c : STerm}, Chain c →
    Dω (.app c z) ∧ Cold (.app c z)
  | _, .base h d => by
    have hw : LightL (.app (.app .s (tower d)) z) := .tw d hz
    have hc1 : Conv (.app (.app (.app .s (tower (h + 1))) (tower (d + 1))) z)
        (.app (.app (tower h) (.app (.app .s (tower d)) z)) (.app z (.app (.app .s (tower d)) z))) :=
      (conv_redex _ _ _).trans (conv_redex _ _ _)
    have hD : Dω (.app z (.app (.app .s (tower d)) z)) :=
      light_prod (nf_Dω _ hw.nf) hz
    have hcold := light_cold_prod hz (.app (.app .s (tower d)) z)
    refine ⟨Dω_conv (Dω_heavy (tower_app_Dω h (nf_Dω _ hw.nf)) hD (heavy_of_cold hcold)) hc1.symm,
      cold_up hcold ((clt_app _ _).le.conv_right hc1.symm)⟩
  | _, .pre h (p := p) hp => by
    obtain ⟨h1, h2⟩ := chain_light hz hp
    have hc1 := conv_redex (tower h) p z
    exact ⟨Dω_conv (Dω_heavy (tower_app_Dω h (nf_Dω _ hz.nf)) h1 (heavy_of_cold h2)) hc1.symm,
      cold_up h2 ((clt_app _ _).le.conv_right hc1.symm)⟩

theorem chain_Dω {c : STerm} (h : Chain c) : Dω c := by
  induction h with
  | base h d =>
    exact Dω_stableL (nf_Dω _ (nf_tower (h + 2))) (stable_Sb (tower (h + 1)))
      (nf_Dω _ (nf_tower (d + 1)))
  | pre h _ ih => exact Dω_stableL (nf_Dω _ (nf_tower (h + 1))) (stable_Sb (tower h)) ih

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def PoolA (B : STerm → Prop) (a : STerm) : Prop :=
  Chain a ∨ B a ∨ ∃ j U, a = .app (.app .s (tower j)) U ∧ B U

structure Pool (Ds B : STerm → Prop) : Prop where
  mem : ∀ {F}, B F → Ds F
  dull : ∀ {F}, B F → ¬ Ready F
  head : ∀ {F a b}, B F → HEval F (.app (.app .s a) b) → CLe a b ∧ B b ∧ PoolA B a

section
variable {Ds B : STerm → Prop}

theorem pool_ray (hP : Pool Ds B) : ∀ {k : ℕ} {p q : STerm}, B p → RayN k p q → B q
  | 0, _, _, hp, hk => by
    have e := hk
    subst e
    exact hp
  | _ + 1, _, _, hp, ⟨y, ⟨x, hx⟩, hk⟩ => pool_ray hP (hP.head hp hx).2.1 hk

theorem pool_hl (hP : Pool Ds B) {q : STerm} (hq : B q) (hs : ¬ ∃ y, RayStep y q) : HL q := by
  rintro ⟨V, hV⟩
  rcases hV.isHead with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
  · exact hP.dull hq (Or.inl (heval_to_s hV))
  · exact hP.dull hq (Or.inr (Or.inl ⟨x, heval_to_Sx hV x rfl⟩))
  · exact hs ⟨y, x, hV⟩

theorem pool_cold (hP : Pool Ds B) {p : STerm} (hp : B p) (z : STerm) : Cold (.app p z) := by
  by_cases hfin : ∃ k q, RayN k p q ∧ ¬ ∃ y, RayStep y q
  · obtain ⟨k, q, hk, hq⟩ := hfin
    have hq' := pool_hl hP (pool_ray hP hp hk) hq
    have hc : Cold (.app q z) := fun h => by
      have := reach_stable (hq'.app z).stable h
      cases this
    exact cold_up hc (ray_le_app ⟨k, q, hk, .refl _⟩ z)
  · have hfin' : ∀ k q, RayN k p q → ∃ y, RayStep y q := fun k q hk => by
      by_contra hn
      exact hfin ⟨k, q, hk, hn⟩
    have hall : ∀ j, ∃ q, RayN j p q := by
      intro j
      induction j with
      | zero => exact ⟨p, rfl⟩
      | succ j ih =>
        obtain ⟨q, hq⟩ := ih
        obtain ⟨y, hy⟩ := hfin' j q hq
        exact ⟨y, RayN.succ' hq hy⟩
    choose g hg using hall
    have hstep : ∀ j, CLt (.app (g (j + 1)) z) (.app (g j) z) := by
      intro j
      obtain ⟨u, h1, h2⟩ := RayN.split (k := j) (l := 1) (hg (j + 1))
      rw [RayN.det h1 (hg j)] at h2
      obtain ⟨y, hy, hy'⟩ := h2
      have e : y = g (j + 1) := hy'
      rw [e] at hy
      exact ray_step_lt hy z
    have hlt : ∀ i j, i < j → CLt (.app (g j) z) (.app (g i) z) := by
      intro i j hij
      induction hij with
      | refl => exact hstep i
      | step _ ih => exact (hstep _).trans_le ih.le
    intro hr
    obtain ⟨K, hK⟩ := rayReach_iff.1 hr
    exact ray_inf_cuts hK (fun j => .app (g j) z) (fun j => S_le _)
      (fun j => ray_le_app ⟨j, g j, hg j, .refl _⟩ z) hlt

theorem pool_nolight (hP : Pool Ds B) {a : STerm} (ha : B a) (z : STerm) :
    NoLight z (.app a z) := by
  intro y hzy hya hly
  obtain ⟨k, p, hk, hp⟩ := fact1 hzy hya
  exact Light.not_cold hly (cold_up (pool_cold hP (pool_ray hP ha hk) z) hp)

end

theorem prec_cases {p f : STerm} (h : Prec p f) :
    Conv f p ∨ ∃ a b, HEval f (.app (.app .s a) b) ∧ (Prec p b ∨ (CLe a b ∧ Prec p a)) := by
  obtain ⟨p0, hr, hc⟩ := h
  rcases ReflTransGen.cases_head hr with e | ⟨q, ⟨a, b, hab, h1⟩, hq⟩
  · subst e
    exact Or.inl hc
  · right
    refine ⟨a, b, hab, ?_⟩
    rcases h1 with h1 | ⟨h1, h2⟩
    · exact Or.inl (prec_conv ⟨p0, hq, hc⟩ h1)
    · exact Or.inr ⟨h2, prec_conv ⟨p0, hq, hc⟩ h1⟩

theorem HL.conv {t t' : STerm} (h : HL t) (hc : Conv t t') : HL t' := by
  rintro ⟨V, hV⟩
  obtain ⟨W, hW, -⟩ := heval_conv hc.symm hV
  exact h ⟨W, hW⟩

theorem inQ_hl {f : STerm} (h : HL f) : InQ f := by
  intro p hp
  rcases prec_cases hp with hc | ⟨a, b, hab, -⟩
  · have h' := h.conv hc
    exact ⟨fun ⟨c, hc'⟩ => h' ⟨_, hc'⟩, fun ⟨a, b, hab, _⟩ => h' ⟨_, hab⟩⟩
  · exact (h ⟨_, hab⟩).elim

theorem hl_dull {t : STerm} (h : HL t) : ¬ Ready t := by
  rintro (rfl | ⟨x, rfl⟩ | ⟨k, b, hk⟩)
  · exact h ⟨_, .s⟩
  · exact h ⟨_, heval_Sb x⟩
  · exact h ⟨_, hk⟩

theorem prec_hl {c f : STerm} (h : HL f) (hp : Prec (.app .s c) f) : False :=
  (inQ_hl h _ hp).1 ⟨c, heval_Sb c⟩

section
variable {Ds B : STerm → Prop}

theorem B_wide (hP : Pool Ds B) {b : STerm} (hb : B b) : ¬ IsTower b :=
  fun ⟨k, hk⟩ => hP.dull hb (hk ▸ tower_ready k)

theorem appS_wide (hP : Pool Ds B) {b : STerm} (hb : B b) : ¬ IsTower (.app b .s) := by
  rintro ⟨k, hk⟩
  cases k with
  | zero =>
    have e : STerm.app b .s = .s := hk
    cases e
  | succ k =>
    have e : STerm.app b .s = .app .s (tower k) := hk
    injection e with e1 _
    subst e1
    exact hP.dull hb (Or.inl rfl)

theorem tower_ne_s_succ (k : ℕ) : STerm.s ≠ tower (k + 1) := by simp [tower]

theorem chain_ne_s {c : STerm} (h : Chain c) : c ≠ .s := by
  cases h <;> simp

theorem poolA_ready (hP : Pool Ds B) {c : STerm} (hc : PoolA B c) (hr : Ready (.app c .s)) :
    ∃ w, c = .app (.app .s .s) w ∧ (Chain w ∨ B w) := by
  rcases (ready_app_tower_iff ⟨0, rfl⟩).1 hr with ht | ⟨w, hw⟩ | ⟨p, hp, -⟩
  · rcases hc with hc | hc | ⟨j, U, rfl, -⟩
    · exact (hc.wide ht).elim
    · exact (B_wide hP hc ht).elim
    · exact (lightL_tw_wide j U ht).elim
  · rcases hc with hc | hc | ⟨j, U, rfl, hU⟩
    · cases hc with
      | base h d =>
        obtain ⟨e, -⟩ := heval_bin_inj hw (heval_lit _ _)
        exact (tower_ne_s_succ h e).elim
      | pre h hp' =>
        obtain ⟨e1, e2⟩ := heval_bin_inj hw (heval_lit _ _)
        subst e2
        cases h with
        | zero => exact ⟨w, rfl, Or.inl hp'⟩
        | succ k => exact (tower_ne_s_succ k e1).elim
    · exact (hP.dull hc (Or.inr (Or.inr ⟨0, w, hw⟩))).elim
    · obtain ⟨e1, e2⟩ := heval_bin_inj hw (heval_lit _ _)
      subst e2
      cases j with
      | zero => exact ⟨w, rfl, Or.inr hU⟩
      | succ k => exact (tower_ne_s_succ k e1).elim
  · rcases hc with hc | hc | ⟨j, U, rfl, hU⟩
    · cases hc with
      | base h d =>
        obtain ⟨-, e⟩ := heval_bin_inj hp (heval_lit _ _)
        exact (tower_ne_s_succ d e).elim
      | pre h hp' =>
        obtain ⟨-, e⟩ := heval_bin_inj hp (heval_lit _ _)
        exact (chain_ne_s hp' e.symm).elim
    · obtain ⟨-, hS, -⟩ := hP.head hc hp
      exact (hP.dull hS (Or.inl rfl)).elim
    · obtain ⟨-, e⟩ := heval_bin_inj hp (heval_lit _ _)
      subst e
      exact (hP.dull hU (Or.inl rfl)).elim

theorem heval_SSw (w b : STerm) :
    HEval (.app (.app (.app (.app .s .s) w) .s) (.app b .s))
      (.app (.app .s (.app b .s)) (.app (.app w .s) (.app b .s))) :=
  .jump (.jump (heval_lit _ _) (heval_lit _ _)) (heval_lit _ _)

def RS (B : STerm → Prop) (t : STerm) : Prop :=
  (∃ F, B F ∧ t = .app F .s) ∨ ∃ c b, PoolA B c ∧ B b ∧ t = .app (.app c .s) (.app b .s)

theorem rs2_head (hP : Pool Ds B) {c b V : STerm} (hc : PoolA B c) (hb : B b)
    (h : HEval (.app (.app c .s) (.app b .s)) V) :
    ∃ x y, V = .app (.app .s x) y ∧ CLe x y ∧ RS B x ∧ RS B y := by
  have hr : Ready (.app c .s) := ready_of_has_head (appS_wide hP hb) h
  obtain ⟨w, rfl, hw⟩ := poolA_ready hP hc hr
  rw [HEval.deterministic h (heval_SSw w b)]
  refine ⟨_, _, rfl, (clt_app _ _).le, Or.inl ⟨b, hb, rfl⟩, Or.inr ⟨w, b, ?_, hb, rfl⟩⟩
  rcases hw with hw | hw
  · exact Or.inl hw
  · exact Or.inr (Or.inl hw)

theorem rs_head (hP : Pool Ds B) {t V : STerm} (ht : RS B t) (h : HEval t V) :
    ∃ x y, V = .app (.app .s x) y ∧ CLe x y ∧ RS B x ∧ RS B y := by
  rcases ht with ⟨F, hF, rfl⟩ | ⟨c, b, hc, hb, rfl⟩
  · cases h with
    | nullary hf => exact (hP.dull hF (Or.inl (heval_to_s hf))).elim
    | unary hf => exact (hP.dull hF (Or.inr (Or.inl ⟨_, heval_to_Sx hf _ rfl⟩))).elim
    | jump hf hv =>
      obtain ⟨-, hb, ha⟩ := hP.head hF hf
      exact rs2_head hP ha hb hv
  · exact rs2_head hP hc hb h

theorem rsc_mv (hP : Pool Ds B) {f q : STerm} (hf : ∃ t0, RS B t0 ∧ Conv f t0) (h : Mv f q) :
    ∃ t0, RS B t0 ∧ Conv q t0 := by
  obtain ⟨t0, ht0, hc⟩ := hf
  obtain ⟨a, b, hab, h1⟩ := h
  obtain ⟨x', y', hW, hx, hy⟩ := heval_conv_bin hc hab
  obtain ⟨x, y, e, -, hrx, hry⟩ := rs_head hP ht0 hW
  cases e
  rcases h1 with h1 | ⟨h1, -⟩
  · exact ⟨_, hry, h1.trans hy⟩
  · exact ⟨_, hrx, h1.trans hx⟩

theorem rs_inQ (hP : Pool Ds B) {t : STerm} (ht : RS B t) : InQ t := by
  intro p ⟨p0, hr, hc⟩
  have key : ∀ q, ReflTransGen Mv t q → ∃ t0, RS B t0 ∧ Conv q t0 := by
    intro q hq
    induction hq with
    | refl => exact ⟨t, ht, .refl _⟩
    | tail _ hm ih => exact rsc_mv hP ih hm
  obtain ⟨t0, ht0, hq⟩ := key p0 hr
  have hpt : Conv p t0 := hc.symm.trans hq
  constructor
  · rintro ⟨c, hc'⟩
    obtain ⟨x', hx', -⟩ := heval_conv_un hpt hc'
    obtain ⟨x, y, e, -⟩ := rs_head hP ht0 hx'
    cases e
  · rintro ⟨a, b, hab, hn⟩
    obtain ⟨x', y', hW, hx, hy⟩ := heval_conv_bin hpt hab
    obtain ⟨x, y, e, hxy, -⟩ := rs_head hP ht0 hW
    cases e
    exact hn ((hxy.conv_left hx.symm).conv_right hy.symm)

theorem rs_wide (hP : Pool Ds B) {t : STerm} (ht : RS B t) : ¬ IsTower t := by
  rcases ht with ⟨F, hF, rfl⟩ | ⟨c, b, -, hb, rfl⟩
  · exact appS_wide hP hF
  · exact wide_app (appS_wide hP hb)

theorem rs_dull (hP : Pool Ds B) {t : STerm} (ht : RS B t) : ¬ Ready t := by
  rintro (rfl | ⟨x, rfl⟩ | ⟨k, b, hk⟩)
  · rcases ht with ⟨F, -, e⟩ | ⟨c, b, -, -, e⟩ <;> cases e
  · rcases ht with ⟨F, hF, e⟩ | ⟨c, b, hc, -, e⟩
    · injection e with e1 _
      subst e1
      exact hP.dull hF (Or.inl rfl)
    · injection e with e1 _
      cases e1
  · obtain ⟨x, y, e, -, hx, -⟩ := rs_head hP ht hk
    injection e with e1 _
    injection e1 with _ e2
    subst e2
    exact rs_wide hP hx ⟨k, rfl⟩

theorem pool_Q (hP : Pool Ds B) {F z : STerm} (hF : B F) (hz : Light z) : InQ (.app F z) := by
  obtain ⟨z0, hz0, hc⟩ := hz
  refine InQ.conv ?_ (conv_appR hc.symm)
  cases hz0 with
  | s => exact rs_inQ hP (Or.inl ⟨F, hF, rfl⟩)
  | tw k _ => exact inQ_hl (hl_of_dull (hP.dull hF) (lightL_tw_wide k _))

theorem pool_dull_app (hP : Pool Ds B) {F z0 : STerm} (hF : B F) (hz0 : LightL z0) :
    ¬ Ready (.app F z0) := by
  cases hz0 with
  | s => exact rs_dull hP (Or.inl ⟨F, hF, rfl⟩)
  | tw k _ => exact hl_dull (hl_of_dull (hP.dull hF) (lightL_tw_wide k _))

end

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem qseq_wide1 {x y : STerm} (hy : ¬ IsTower y) : ∀ i, ¬ IsTower (qseq x y (i + 1))
  | 0 => hy
  | i + 1 => wide_app (qseq_wide1 hy i)

theorem qseq_hl' {x y : STerm} (hy : ¬ IsTower y) (m : ℕ) (h1 : ¬ Ready (qseq x y m))
    (h2 : ¬ Ready (qseq x y (m + 1))) : ∀ i, HL (qseq x y (m + i + 2)) := by
  have key : ∀ i, ¬ Ready (qseq x y (m + i)) ∧ ¬ Ready (qseq x y (m + i + 1)) := by
    intro i
    induction i with
    | zero => exact ⟨h1, h2⟩
    | succ i ih =>
      have : HL (qseq x y (m + i + 2)) := hl_of_dull ih.1 (qseq_wide1 hy (m + i))
      exact ⟨ih.2, hl_dull this⟩
  intro i
  exact hl_of_dull (key i).1 (qseq_wide1 hy (m + i))

theorem prec_lit_bin {x y c : STerm} (h : Prec (.app .s c) (.app (.app .s x) y)) :
    Prec (.app .s c) x ∨ Prec (.app .s c) y := by
  rcases prec_cases h with hc | ⟨a, b, hab, h1⟩
  · obtain ⟨x', hx', -⟩ := heval_conv_un hc.symm (heval_Sb c)
    cases HEval.deterministic hx' (heval_lit x y)
  · obtain ⟨rfl, rfl⟩ := heval_bin_inj hab (heval_lit x y)
    rcases h1 with h1 | ⟨-, h1⟩
    · exact Or.inr h1
    · exact Or.inl h1

theorem not_ready_lit {u y : STerm} (hw : ¬ IsTower u) : ¬ Ready (.app (.app .s u) y) := by
  rintro (e | ⟨x, e⟩ | ⟨k, b, hk⟩)
  · cases e
  · injection e with e1 _
    cases e1
  · obtain ⟨e, -⟩ := heval_bin_inj hk (heval_lit _ _)
    exact hw ⟨k, e.symm⟩

theorem lightL_app_dull {u : STerm} (hw : ¬ IsTower u) (k : ℕ) (t : STerm) :
    ¬ Ready (.app (.app (.app .s (tower k)) t) u) := by
  rintro (e | ⟨x, e⟩ | ⟨j, b, hk⟩)
  · cases e
  · injection e with e1 _
    cases e1
  · obtain ⟨e, -⟩ := heval_bin_inj hk (heval_tower k t u)
    exact qseq_wide hw k ⟨j, e.symm⟩

theorem lu_q3 {u : STerm} (hw : ¬ IsTower u) (hd : ¬ Ready u) (hq : InQ u) {t : STerm}
    (ht : LightL t) :
    ¬ Ready (.app (.app t u) (.app u (.app t u))) ∧
      ∀ c, ¬ Prec (.app .s c) (.app (.app t u) (.app u (.app t u))) := by
  cases ht with
  | s =>
    refine ⟨not_ready_lit hw, fun c h => ?_⟩
    rcases prec_lit_bin h with h | h
    · exact not_InQ_unary h hq
    · exact prec_hl (hl_of_dull hd (wide_app hw)) h
  | @tw k t' _ =>
    have hl : HL (.app (.app (.app (.app .s (tower k)) t') u)
        (.app u (.app (.app (.app .s (tower k)) t') u))) :=
      hl_of_dull (lightL_app_dull hw k t') (wide_app (wide_app hw))
    exact ⟨hl_dull hl, fun c h => prec_hl hl h⟩

theorem lu_unary {u : STerm} (hw : ¬ IsTower u) (hd : ¬ Ready u) (hq : InQ u) :
    ∀ {t : STerm}, LightL t → ∀ c, Prec (.app .s c) (.app t u) → Conv c u
  | _, .s, c, h => by
    rcases prec_cases h with hc | ⟨a, b, hab, -⟩
    · exact (conv_Sx_iff.1 hc).symm
    · exact (stable_Sb u a b hab).elim
  | _, .tw k (t := t') ht', c, h => by
    have hh := heval_tower k t' u
    have hy : ¬ IsTower (.app t' u) := wide_app hw
    have h2 : HL (qseq u (.app t' u) 2) := hl_of_dull hd hy
    obtain ⟨h3r, h3p⟩ := lu_q3 hw hd hq ht'
    have hq' : ∀ i, Prec (.app .s c) (qseq u (.app t' u) i) → Conv c u := by
      intro i hi
      match i with
      | 0 => exact (not_InQ_unary hi hq).elim
      | 1 => exact lu_unary hw hd hq ht' c hi
      | 2 => exact (prec_hl h2 hi).elim
      | 3 => exact (h3p c hi).elim
      | i + 4 =>
        have := qseq_hl' hy 2 (hl_dull h2) h3r i
        rw [show 2 + i + 2 = i + 4 by omega] at this
        exact (prec_hl this hi).elim
    rcases prec_cases h with hc | ⟨a, b, hab, h1⟩
    · obtain ⟨x', hx', -⟩ := heval_conv_un hc.symm (heval_Sb c)
      cases HEval.deterministic hx' hh
    · obtain ⟨rfl, rfl⟩ := heval_bin_inj hab hh
      rcases h1 with h1 | ⟨-, h1⟩
      · exact hq' _ h1
      · exact hq' _ h1

section
variable {Ds B : STerm → Prop}

theorem tu_unary (hS : StageP Ds) (hω : ∀ t, Dω t → Ds t) (hP : Pool Ds B) {U z c : STerm}
    (j : ℕ) (hU : B U) (hz : Light z)
    (h : Prec (.app .s c) (.app (.app (.app .s (tower j)) U) z)) : Ds c ∨ Conv c (.app U z) := by
  obtain ⟨z0, hz0, hcz⟩ := hz
  have h' : Prec (.app .s c) (.app (.app (.app .s (tower j)) U) z0) := prec_conv h (conv_appR hcz)
  have hcu : Conv (.app U z0) (.app U z) := conv_appR hcz.symm
  suffices H : Ds c ∨ Conv c (.app U z0) by
    rcases H with H | H
    · exact Or.inl H
    · exact Or.inr (H.trans hcu)
  have hw : ¬ IsTower (.app U z0) := by
    cases hz0 with
    | s => exact appS_wide hP hU
    | @tw k t _ => exact wide_app (lightL_tw_wide k t)
  have hd : ¬ Ready (.app U z0) := pool_dull_app hP hU hz0
  have hq : InQ (.app U z0) := pool_Q hP hU ⟨z0, hz0, .refl _⟩
  have hh := heval_tower j U z0
  have hz0D : Ds z0 := hω _ (nf_Dω _ hz0.nf)
  have h3 : HL (qseq z0 (.app U z0) 3) := hl_of_dull hd (wide_app hw)
  obtain ⟨h4r, h4p⟩ := lu_q3 hw hd hq hz0
  have hq' : ∀ i, Prec (.app .s c) (qseq z0 (.app U z0) i) → Ds c ∨ Conv c (.app U z0) := by
    intro i hi
    match i with
    | 0 =>
      have h1 : Ds (.app .s c) := hS.down (prec_le hi) hz0D
      exact Or.inl (hS.down (clt_app .s c).le h1)
    | 1 => exact (not_InQ_unary hi hq).elim
    | 2 => exact Or.inr (lu_unary hw hd hq hz0 c hi)
    | 3 => exact (prec_hl h3 hi).elim
    | 4 => exact (h4p c hi).elim
    | i + 5 =>
      have := qseq_hl' hw 3 (hl_dull h3) h4r i
      rw [show 3 + i + 2 = i + 5 by omega] at this
      exact (prec_hl this hi).elim
  rcases prec_cases h' with hc | ⟨a, b, hab, h1⟩
  · obtain ⟨x', hx', -⟩ := heval_conv_un hc.symm (heval_Sb c)
    cases HEval.deterministic hx' hh
  · obtain ⟨rfl, rfl⟩ := heval_bin_inj hab hh
    rcases h1 with h1 | ⟨-, h1⟩
    · exact hq' _ h1
    · exact hq' _ h1

theorem extras_of_pool (hS : StageP Ds) (hω : ∀ t, Dω t → Ds t) (hP : Pool Ds B) :
    Extras Ds (DSucc Ds B) B := by
  intro F hF
  refine ⟨hP.mem hF, ?_⟩
  by_cases hst : Stable F
  · exact Or.inl hst
  right
  simp only [Stable, not_forall, not_not] at hst
  obtain ⟨a, b, hab⟩ := hst
  obtain ⟨hle, hb, ha⟩ := hP.head hF hab
  refine ⟨a, b, hab, hb, fun z hz hDz => ?_⟩
  have hbz : DSucc Ds B (.app b z) := .light hz hDz (hP.mem hb) (Or.inr hb)
  refine ⟨heavy_of_cold (pool_cold hP hb z), hbz, ?_⟩
  rcases ha with ha | ha | ⟨j, U, rfl, hU⟩
  · obtain ⟨z0, hz0, hc⟩ := hz
    have h1 : Ds (.app a z) := hω _ (Dω_conv (chain_light hz0 ha).1 (conv_appR hc.symm))
    exact ⟨.small h1, Or.inl h1⟩
  · refine ⟨.light hz hDz (hP.mem ha) (Or.inr ha), Or.inr ⟨?_, q_unaryOK (pool_Q hP ha hz)⟩⟩
    exact Or.inr ⟨a, b, z, ⟨hle, CLe.refl _, hz, pool_nolight hP ha z⟩, CLe.refl _⟩
  · have hc := conv_redex (tower j) U z
    have hUz : CLe (.app U z) (.app (.app (.app .s (tower j)) U) z) :=
      (clt_app _ _).le.conv_right hc.symm
    have hD : DSucc Ds B (.app (.app (.app .s (tower j)) U) z) :=
      .down (dsucc_heavy (heavy_of_cold (pool_cold hP hU z))
        (.light hz hDz (hP.mem hU) (Or.inr hU)) (hω _ (tower_app_Dω j (light_Dω hz))))
        (cle_of_conv hc.symm)
    have hNL : NoLight z (.app (.app (.app .s (tower j)) U) z) := by
      intro y hzy hya hly
      rcases CLe.total hya hUz with h' | h'
      · exact pool_nolight hP hU z y hzy h' hly
      · exact Light.not_cold hly (cold_up (pool_cold hP hU z) h')
    have hLam : InLam (.app b z) (.app (.app (.app .s (tower j)) U) z) :=
      Or.inr ⟨_, b, z, ⟨hle, CLe.refl _, hz, hNL⟩, CLe.refl _⟩
    refine ⟨hD, Or.inr ⟨hLam, fun c hc' => ?_⟩⟩
    rcases tu_unary hS hω hP j hU hz hc' with h1 | h1
    · exact Or.inr (Or.inl h1)
    · refine Or.inr (Or.inr ⟨lam_down hLam (hUz.conv_left h1.symm), ?_, ?_⟩)
      · exact (pool_Q hP hU hz).conv h1.symm
      · exact cold_conv (pool_cold hP hU z) h1.symm

end

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def TU (j : ℕ) (U : STerm) : STerm := .app (.app .s (tower j)) U

inductive B1 : STerm → Prop
  | hl {t : STerm} : HL t → Dω t → B1 t
  | ch {p q : STerm} : Chain p → Chain q → B1 (.app p q)
  | chB {p q : STerm} : Chain p → B1 q → B1 (.app p q)
  | tu (j : ℕ) {U q : STerm} : B1 U → Chain q → B1 (.app (TU j U) q)
  | tuB (j : ℕ) {U q : STerm} : B1 U → B1 q → B1 (.app (TU j U) q)

theorem hl_cold {t : STerm} (h : HL t) : Cold t := fun hr => by
  have e := reach_stable h.stable hr
  subst e
  exact h ⟨_, .s⟩

theorem B1.facts {F : STerm} (h : B1 F) : Dω F ∧ Cold F ∧ ¬ IsTower F := by
  induction h with
  | hl h1 h2 => exact ⟨h2, hl_cold h1, h1.wide⟩
  | ch hp hq =>
    exact ⟨Dω_heavy (chain_Dω hp) (chain_Dω hq) (heavy_of_cold (chain_cold hq)),
      cold_up (chain_cold hq) (clt_app _ _).le, wide_app hq.wide⟩
  | chB hp _ ih =>
    exact ⟨Dω_heavy (chain_Dω hp) ih.1 (heavy_of_cold ih.2.1), cold_up ih.2.1 (clt_app _ _).le,
      wide_app ih.2.2⟩
  | tu j _ hq ih =>
    have hU : Dω (TU j _) := Dω_heavy (nf_Dω _ (nf_tower (j + 1))) ih.1 (heavy_of_cold ih.2.1)
    exact ⟨Dω_heavy hU (chain_Dω hq) (heavy_of_cold (chain_cold hq)),
      cold_up (chain_cold hq) (clt_app _ _).le, wide_app hq.wide⟩
  | tuB j _ _ ihU ihq =>
    have hU : Dω (TU j _) := Dω_heavy (nf_Dω _ (nf_tower (j + 1))) ihU.1 (heavy_of_cold ihU.2.1)
    exact ⟨Dω_heavy hU ihq.1 (heavy_of_cold ihq.2.1), cold_up ihq.2.1 (clt_app _ _).le,
      wide_app ihq.2.2⟩

theorem B1.dull {F : STerm} (h : B1 F) : ¬ Ready F := by
  cases h with
  | hl h1 _ => exact hl_dull h1
  | ch hp hq => exact fun hr => hp.wide ((ready_app_iff hq.wide).1 hr)
  | chB hp hq => exact fun hr => hp.wide ((ready_app_iff hq.facts.2.2).1 hr)
  | tu j _ hq => exact fun hr => lightL_tw_wide j _ ((ready_app_iff hq.wide).1 hr)
  | tuB j _ hq => exact fun hr => lightL_tw_wide j _ ((ready_app_iff hq.facts.2.2).1 hr)

theorem kq_facts {q : STerm} (h : Chain q ∨ B1 q) : Dω q ∧ Cold q ∧ ¬ IsTower q := by
  rcases h with h | h
  · exact ⟨chain_Dω h, chain_cold h, h.wide⟩
  · exact h.facts

theorem B1_dull_prod {u v : STerm} (hu : B1 u) (hv : Dω v) (hc : Cold v) (hw : ¬ IsTower v) :
    B1 (.app u v) :=
  .hl (hl_of_dull hu.dull hw) (Dω_heavy hu.facts.1 hv (heavy_of_cold hc))

theorem B1_seq {q q1 : STerm} (hq : Chain q ∨ B1 q) (h1 : PoolA B1 q1) (hD : Dω q1)
    (hc : Cold q1) (hw : ¬ IsTower q1) (hch : Chain q → Chain q1 ∨ B1 q1) :
    ∀ i, B1 (qseq q q1 (i + 2)) := by
  have h2 : B1 (qseq q q1 2) := by
    rcases hq with hq | hq
    · rcases hch hq with h | h
      · exact .ch hq h
      · exact .chB hq h
    · exact B1_dull_prod hq hD hc hw
  have h3 : B1 (qseq q q1 3) := by
    rcases h1 with h | h | ⟨j, U, rfl, hU⟩
    · exact .chB h h2
    · exact B1_dull_prod h h2.facts.1 h2.facts.2.1 h2.facts.2.2
    · exact .tuB j hU h2
  have key : ∀ i, B1 (qseq q q1 (i + 2)) ∧ B1 (qseq q q1 (i + 3)) := by
    intro i
    induction i with
    | zero => exact ⟨h2, h3⟩
    | succ i ih =>
      exact ⟨ih.2, B1_dull_prod ih.1 ih.2.facts.1 ih.2.facts.2.1 ih.2.facts.2.2⟩
  exact fun i => (key i).1

theorem qseq_le_succ' (x y : STerm) (hxy : CLe x y) : ∀ i, CLe (qseq x y i) (qseq x y (i + 1))
  | 0 => hxy
  | i + 1 => (clt_app (qseq x y i) (qseq x y (i + 1))).le

theorem chain_ready {c : STerm} (h : Chain c) : Ready c := by
  cases h <;> exact Or.inr (Or.inr ⟨_, _, heval_lit _ _⟩)

theorem B1_head {F a b : STerm} (hF : B1 F) (h : HEval F (.app (.app .s a) b)) :
    CLe a b ∧ B1 b ∧ PoolA B1 a := by

  have gen : ∀ (n : ℕ) (c q : STerm), (Chain q ∨ B1 q) → PoolA B1 (.app c q) → Dω (.app c q) →
      Cold (.app c q) → (Chain q → Chain (.app c q) ∨ B1 (.app c q)) →
      (n = 0 → B1 (.app c q)) →
      HEval (.app (.app (.app .s (tower n)) c) q) (.app (.app .s a) b) →
      CLe a b ∧ B1 b ∧ PoolA B1 a := by
    intro n c q hq h1 hD hc hch h0 hh
    have hw : ¬ IsTower (.app c q) := wide_app (kq_facts hq).2.2
    have hseq := B1_seq hq h1 hD hc hw hch
    obtain ⟨rfl, rfl⟩ := heval_bin_inj hh (heval_tower n c q)
    refine ⟨qseq_le_succ' q (.app c q) (clt_app c q).le n, ?_, ?_⟩
    · cases n with
      | zero => exact h0 rfl
      | succ n => exact hseq n
    · match n with
      | 0 => exact hq.elim Or.inl (fun hq => Or.inr (Or.inl hq))
      | 1 => exact h1
      | n + 2 => exact Or.inr (Or.inl (hseq n))
  cases hF with
  | hl h1 _ => exact (h1 ⟨_, h⟩).elim
  | @ch p q hp hq =>
    cases hp with
    | base hh d =>
      exact gen (hh + 1) (tower (d + 1)) q (Or.inl hq) (Or.inl (.pre d hq))
        (chain_Dω (.pre d hq)) (chain_cold (.pre d hq)) (fun _ => Or.inl (.pre d hq))
        (fun e => by cases e) h
    | @pre hh c hc =>
      exact gen hh c q (Or.inl hq) (Or.inr (Or.inl (.ch hc hq))) (B1.ch hc hq).facts.1
        (B1.ch hc hq).facts.2.1 (fun _ => Or.inr (.ch hc hq)) (fun _ => .ch hc hq) h
  | @chB p q hp hq =>
    cases hp with
    | base hh d =>
      have hT : Dω (.app (tower (d + 1)) q) :=
        Dω_stableL (nf_Dω _ (nf_tower (d + 1))) (stable_tower (d + 1)) hq.facts.1
      exact gen (hh + 1) (tower (d + 1)) q (Or.inr hq) (Or.inr (Or.inr ⟨d, q, rfl, hq⟩)) hT
        (cold_up hq.facts.2.1 (clt_app _ _).le) (fun hc => (hq.dull (chain_ready hc)).elim)
        (fun e => by cases e) h
    | @pre hh c hc =>
      exact gen hh c q (Or.inr hq) (Or.inr (Or.inl (.chB hc hq))) (B1.chB hc hq).facts.1
        (B1.chB hc hq).facts.2.1 (fun _ => Or.inr (.chB hc hq)) (fun _ => .chB hc hq) h
  | @tu j U q hU hq =>
    have hUq : B1 (.app U q) := B1_dull_prod hU (chain_Dω hq) (chain_cold hq) hq.wide
    exact gen j U q (Or.inl hq) (Or.inr (Or.inl hUq)) hUq.facts.1 hUq.facts.2.1
      (fun _ => Or.inr hUq) (fun _ => hUq) h
  | @tuB j U q hU hq =>
    have hUq : B1 (.app U q) := B1_dull_prod hU hq.facts.1 hq.facts.2.1 hq.facts.2.2
    exact gen j U q (Or.inr hq) (Or.inr (Or.inl hUq)) hUq.facts.1 hUq.facts.2.1
      (fun _ => Or.inr hUq) (fun _ => hUq) h

theorem pool_B1 : Pool Dω B1 where
  mem := fun h => h.facts.1
  dull := fun h => h.dull
  head := fun hF h => B1_head hF h

theorem extras_B1 : Extras Dω (DSucc Dω B1) B1 :=
  extras_of_pool stageP_Dω (fun _ h => h) pool_B1

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def tA (a : ℕ) (s : ℕ × ℕ) : STerm := .app (.app (G a) .s) (.app (Zs (zstep s)) .s)

def B2 (t : STerm) : Prop := (∃ s a, a ≤ zlab s ∧ t = tA a s) ∨ ∃ s, t = .app (Zs s) .s

theorem G_chain : ∀ m, Chain (G m)
  | 0 => .base 0 0
  | m + 1 => .pre 0 (G_chain m)

theorem B1_Zs (s : ℕ × ℕ) : B1 (Zs s) := .ch (G_chain _) (G_chain _)

theorem light_s : Light .s := ⟨.s, .s, .refl _⟩

theorem D11_P (s : ℕ × ℕ) : DSucc Dω B1 (.app (Zs s) .s) :=
  .light light_s (.small Dω_s) (B1_Zs s).facts.1 (Or.inr (B1_Zs s))

theorem tA_head {a : ℕ} {s : ℕ × ℕ} {V : STerm} (h : HEval (tA a s) V) :
    ∃ a', a = a' + 1 ∧ V = .app (.app .s (.app (Zs (zstep s)) .s)) (tA a' s) := by
  cases a with
  | zero => exact (hl_G0S ⟨zstep s, rfl⟩ ⟨V, h⟩).elim
  | succ a' => exact ⟨a', rfl, HEval.deterministic h (heval_GsSw a' _)⟩

theorem P_head {s : ℕ × ℕ} {V : STerm} (h : HEval (.app (Zs s) .s) V) : HEval (tA (zlab s) s) V :=
  (jump_iff (heval_Zs s)).1 h

theorem tA_lt (a : ℕ) (s : ℕ × ℕ) : CLt (tA a s) (tA (a + 1) s) := head_lt (heval_GsSw a _)

theorem tA_le (s : ℕ × ℕ) (a : ℕ) : ∀ d, CLe (tA a s) (tA (a + d) s)
  | 0 => CLe.refl _
  | d + 1 => (tA_le s a d).trans (tA_lt (a + d) s).le

theorem P'_wide (s : ℕ × ℕ) : ¬ IsTower (.app (Zs (zstep s)) .s) := InW.wide ⟨zstep s, rfl⟩

theorem tA_dull (a : ℕ) (s : ℕ × ℕ) : ¬ Ready (tA a s) := by
  rintro (e | ⟨x, e⟩ | ⟨k, b, hk⟩)
  · cases e
  · injection e with e1 _
    cases e1
  · obtain ⟨a', -, e⟩ := tA_head hk
    injection e with e1 _
    injection e1 with _ e2
    exact P'_wide s ⟨k, e2.symm⟩

theorem P_dull (s : ℕ × ℕ) : ¬ Ready (.app (Zs s) .s) := by
  rintro (e | ⟨x, e⟩ | ⟨k, b, hk⟩)
  · cases e
  · injection e with e1 _
    exact Z_ne_s _ _ e1
  · exact tA_dull (zlab s) s (Or.inr (Or.inr ⟨k, b, P_head hk⟩))

theorem stageP_D11 : StageP (DSucc Dω B1) := stageP_DSucc stageP_Dω extras_B1

theorem tA_head_pool {a : ℕ} {s : ℕ × ℕ} (ha : a ≤ zlab s) {x y : STerm}
    (h : HEval (tA a s) (.app (.app .s x) y)) : CLe x y ∧ B2 y ∧ PoolA B2 x := by
  obtain ⟨a', rfl, e⟩ := tA_head h
  injection e with e1 e2
  injection e1 with _ e3
  subst e2 e3
  exact ⟨(clt_app _ _).le, Or.inl ⟨s, a', by omega, rfl⟩, Or.inr (Or.inl (Or.inr ⟨_, rfl⟩))⟩

theorem pool_B2 : Pool (DSucc Dω B1) B2 where
  mem := by
    rintro F (⟨s, a, ha, rfl⟩ | ⟨s, rfl⟩)
    · have h1 : CLe (tA a s) (.app (Zs s) .s) := by
        have := tA_le s a (zlab s - a)
        rw [show a + (zlab s - a) = zlab s by omega] at this
        exact this.conv_right (conv_Zs_app s .s).symm
      exact stageP_D11.down h1 (D11_P s)
    · exact D11_P s
  dull := by
    rintro F (⟨s, a, -, rfl⟩ | ⟨s, rfl⟩)
    · exact tA_dull a s
    · exact P_dull s
  head := by
    rintro F x y (⟨s, a, ha, rfl⟩ | ⟨s, rfl⟩) h
    · exact tA_head_pool ha h
    · exact tA_head_pool le_rfl (P_head h)

theorem extras_B2 : Extras (DSucc Dω B1) (DSucc (DSucc Dω B1) B2) B2 :=
  extras_of_pool stageP_D11 (fun _ h => .small h) pool_B2

theorem extrasOK : ExtrasOK B1 B2 := ⟨extras_B1, extras_B2⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def DD (t : STerm) : Prop := ∃ n, D1 B1 B2 n t

theorem D1_heavy_succ : ∀ n {f X : STerm}, D1 B1 B2 n f → D1 B1 B2 n X → Heavy X →
    D1 B1 B2 (n + 1) (.app f X)
  | 0, _, _, hf, hX, hh => dsucc_heavy hh (.small hX) hf
  | 1, _, _, hf, hX, hh => dsucc_heavy hh (.small hX) hf
  | _ + 2, _, _, hf, hX, hh => dsucc_heavy hh (.small hX) hf

theorem D1_light_succ : ∀ n {f z : STerm}, D1 B1 B2 n f → Stable f → D1 B1 B2 n z → Light z →
    D1 B1 B2 (n + 1) (.app f z)
  | 0, _, _, hf, hs, hz, hl => .light hl (.small hz) hf (Or.inl hs)
  | 1, _, _, hf, hs, hz, hl => .light hl (.small hz) hf (Or.inl hs)
  | _ + 2, _, _, hf, hs, hz, hl => .light hl (.small hz) hf (Or.inl hs)

theorem DD_heavy {f X : STerm} (hf : DD f) (hX : DD X) (hh : Heavy X) : DD (.app f X) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hX
  exact ⟨max n m + 1, D1_heavy_succ _ (D1_mono (le_max_left n m) hn) (D1_mono (le_max_right n m) hm) hh⟩

theorem DD_stableL {f z : STerm} (hf : DD f) (hs : Stable f) (hz : DD z) : DD (.app f z) := by
  by_cases hl : Light z
  · obtain ⟨n, hn⟩ := hf
    obtain ⟨m, hm⟩ := hz
    exact ⟨max n m + 1, D1_light_succ _ (D1_mono (le_max_left n m) hn) hs
      (D1_mono (le_max_right n m) hm) hl⟩
  · exact DD_heavy hf hz hl

theorem DD_of_Dω {t : STerm} (h : Dω t) : DD t := ⟨0, h⟩

theorem DD_cut {t u : STerm} (h : DD t) (hu : CLe u t) : DD u := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, (stageP_D1 extrasOK n).down hu hn⟩

theorem DD_conv {t t' : STerm} (h : DD t) (hc : Conv t t') : DD t' := DD_cut h (cle_of_conv hc)

theorem DD_head {a b : STerm} (h : DD (.app (.app .s a) b)) : DD a := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, (stageP_D1 extrasOK n).head hn⟩

theorem DD_B1 {f z : STerm} (hf : B1 f) (hz : Light z) : DD (.app f z) :=
  ⟨1, .light hz (.small (light_Dω hz)) hf.facts.1 (Or.inr hf)⟩

theorem DD_B2 {f z : STerm} (hf : B2 f) (hz : Light z) : DD (.app f z) :=
  ⟨2, .light hz (.small (.small (light_Dω hz))) (pool_B2.mem hf) (Or.inr hf)⟩

theorem DD_s : DD .s := DD_of_Dω Dω_s

theorem lightL_head {t : STerm} (h : LightL t) : ∃ V, HEval t V := by
  cases h with
  | s => exact ⟨_, .s⟩
  | tw k _ => exact ⟨_, heval_lit _ _⟩

theorem heavy_of_hl {t : STerm} (h : HL t) : Heavy t := by
  rintro ⟨t0, h0, hc⟩
  obtain ⟨V, hV⟩ := lightL_head h0
  exact h.conv hc ⟨V, hV⟩

theorem lightL_ready {t : STerm} (h : LightL t) : Ready t := by
  cases h with
  | s => exact Or.inl rfl
  | tw k _ => exact Or.inr (Or.inr ⟨k, _, heval_lit _ _⟩)

theorem heavy_of_dull {t : STerm} (h : ¬ Ready t) : Heavy t := by
  rintro ⟨t0, h0, hc⟩
  exact h (ready_conv hc.symm (lightL_ready h0))

theorem heavy_Sx (W : STerm) : Heavy (.app .s W) := by
  rintro ⟨t0, h0, hc⟩
  obtain ⟨x', hx', -⟩ := heval_conv_un hc (heval_Sb W)
  have e := heval_to_Sx hx' x' rfl
  subst e
  cases h0

theorem heavy_head_wide {t x y : STerm} (h : HEval t (.app (.app .s x) y)) (hx : ¬ IsTower x) :
    Heavy t := by
  rintro ⟨t0, h0, hc⟩
  obtain ⟨x', y', hW, hxx, -⟩ := heval_conv_bin hc h
  cases h0 with
  | s => cases hW
  | tw k _ =>
    obtain ⟨e, -⟩ := heval_bin_inj hW (heval_lit _ _)
    subst e
    exact hx ⟨k, conv_tower hxx⟩

def LP (t : STerm) : Prop := ∃ k a, LightL a ∧ t = .app (.app .s (tower k)) a

theorem LP.lightL {t : STerm} (h : LP t) : LightL t := by
  obtain ⟨k, a, ha, rfl⟩ := h
  exact .tw k ha

theorem LP.wide {t : STerm} (h : LP t) : ¬ IsTower t := by
  obtain ⟨k, a, -, rfl⟩ := h
  exact lightL_tw_wide k a

theorem LP.light {t : STerm} (h : LP t) : Light t := ⟨t, h.lightL, .refl _⟩

theorem LP.DD {t : STerm} (h : LP t) : DD t := DD_of_Dω (nf_Dω _ h.lightL.nf)

def PU (U : STerm) : Prop := ¬ IsTower U ∧ DD U ∧ ∀ y, LP y → Heavy (.app U y) ∧ DD (.app U y)

def V23 (U : STerm) : Prop := (∃ W, U = .app .s W ∧ PU W) ∨ (¬ Ready U ∧ PU U)

def InV (U : STerm) : Prop := LP U ∨ V23 U

theorem LP.PU {U : STerm} (h : LP U) : PU U :=
  ⟨h.wide, h.DD, fun y hy => ⟨heavy_of_cold (light_cold_prod h.lightL y),
    DD_of_Dω (light_prod (nf_Dω _ hy.lightL.nf) h.lightL)⟩⟩

theorem PU_S {W : STerm} (h : PU W) : PU (.app .s W) :=
  ⟨fun ht => h.1 (app_isTower ht), DD_stableL DD_s stable_s h.2.1, fun y hy =>
    ⟨heavy_head_wide (heval_lit W y) h.1,
      DD_stableL (DD_stableL DD_s stable_s h.2.1) (stable_Sb W) hy.DD⟩⟩

theorem V23.PU {U : STerm} (h : V23 U) : PU U := by
  rcases h with ⟨W, rfl, hW⟩ | ⟨-, h⟩
  · exact PU_S hW
  · exact h

theorem InV.PU {U : STerm} (h : InV U) : PU U := h.elim LP.PU V23.PU

theorem V23.heavy {U : STerm} (h : V23 U) : Heavy U := by
  rcases h with ⟨W, rfl, -⟩ | ⟨h, -⟩
  · exact heavy_Sx W
  · exact heavy_of_dull h

theorem mkV3 {A B : STerm} (hA : ¬ IsTower A) (hB : ¬ IsTower B) (hD : DD (.app A B))
    (hy : ∀ y, LP y → DD (.app (.app A B) y)) : V23 (.app A B) :=
  Or.inr ⟨dull_of_wide2 hA hB, ⟨wide_app hB, hD, fun y hy' =>
    ⟨heavy_of_hl (hl_of_dull (dull_of_wide2 hA hB) hy'.wide), hy y hy'⟩⟩⟩

theorem dd_app_of_head {t x y : STerm} (h : HEval t (.app (.app .s x) y)) (hx : InV x)
    (hy : InV y) (w : STerm) (hw : LP w) : DD (.app t w) :=
  DD_conv (DD_heavy (hx.PU.2.2 w hw).2 (hy.PU.2.2 w hw).2 (hy.PU.2.2 w hw).1) (conv_bin h).symm

theorem C_23 {A B : STerm} (hA : V23 A) (hB : InV B) : V23 (.app A B) := by
  have hDAB : DD (.app A B) := by
    rcases hB with hB | hB
    · exact (hA.PU.2.2 B hB).2
    · exact DD_heavy hA.PU.2.1 hB.PU.2.1 hB.heavy
  refine mkV3 hA.PU.1 hB.PU.1 hDAB fun y hy => ?_
  rcases hA with ⟨W, rfl, hW⟩ | ⟨hd, -⟩
  · exact DD_conv (DD_heavy (hW.2.2 y hy).2 (hB.PU.2.2 y hy).2 (hB.PU.2.2 y hy).1)
      (conv_redex W B y).symm
  · exact DD_stableL hDAB (hl_of_dull hd hB.PU.1).stable hy.DD

theorem qseq_V23 {x y : STerm} (hx : V23 x) (hy : V23 y) : ∀ i, V23 (qseq x y i) := by
  have key : ∀ i, V23 (qseq x y i) ∧ V23 (qseq x y (i + 1)) := by
    intro i
    induction i with
    | zero => exact ⟨hx, hy⟩
    | succ i ih => exact ⟨ih.2, C_23 ih.1 (Or.inr ih.2)⟩
  exact fun i => (key i).1

theorem C_1x : ∀ {a : STerm}, LightL a → ∀ (k : ℕ) {B : STerm}, V23 B →
    V23 (.app (.app (.app .s (tower k)) a) B)
  | a, ha, k, B, hB => by
    have hq1 : V23 (.app a B) := by
      cases ha with
      | s => exact Or.inl ⟨B, rfl, hB.PU⟩
      | @tw k' a' ha' => exact C_1x ha' k' hB
    have hall := qseq_V23 hB hq1
    have hLP : LP (.app (.app .s (tower k)) a) := ⟨k, a, ha, rfl⟩
    exact mkV3 hLP.wide hB.PU.1 (DD_heavy hLP.DD hB.PU.2.1 hB.heavy)
      (dd_app_of_head (heval_tower k a B) (Or.inr (hall k)) (Or.inr (hall (k + 1))))

theorem C_11 : ∀ {a : STerm}, LightL a → ∀ (k : ℕ) {B : STerm}, LP B →
    V23 (.app (.app (.app .s (tower k)) a) B)
  | a, ha, k, B, hB => by
    have hq1 : V23 (.app a B) := by
      cases ha with
      | s => exact Or.inl ⟨B, rfl, hB.PU⟩
      | @tw k' a' ha' => exact C_11 ha' k' hB
    have hq2 : V23 (.app B (.app a B)) := by
      obtain ⟨j, b, hb, rfl⟩ := hB
      exact C_1x hb j hq1
    have hall : ∀ i, InV (qseq B (.app a B) i) := by
      intro i
      cases i with
      | zero => exact Or.inl hB
      | succ i =>
        rw [qseq_shift]
        exact Or.inr (qseq_V23 hq1 hq2 i)
    have hLP : LP (.app (.app .s (tower k)) a) := ⟨k, a, ha, rfl⟩
    exact mkV3 hLP.wide hB.wide (hLP.PU.2.2 B hB).2
      (dd_app_of_head (heval_tower k a B) (hall k) (hall (k + 1)))

theorem C_all {A B : STerm} (hA : InV A) (hB : InV B) : InV (.app A B) := by
  rcases hA with ⟨k, a, ha, rfl⟩ | hA
  · rcases hB with hB | hB
    · exact Or.inr (C_11 ha k hB)
    · exact Or.inr (C_1x ha k hB)
  · exact Or.inr (C_23 hA hB)

theorem qseq_InV {x y : STerm} (hx : InV x) (hy : InV y) : ∀ i, InV (qseq x y i) := by
  have key : ∀ i, InV (qseq x y i) ∧ InV (qseq x y (i + 1)) := by
    intro i
    induction i with
    | zero => exact ⟨hx, hy⟩
    | succ i ih => exact ⟨ih.2, C_all ih.1 ih.2⟩
  exact fun i => (key i).1

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem light_cases {z : STerm} (h : Light z) : Conv z .s ∨ ∃ z0, LP z0 ∧ Conv z z0 := by
  obtain ⟨z0, h0, hc⟩ := h
  cases h0 with
  | s => exact Or.inl hc
  | tw k ha => exact Or.inr ⟨_, ⟨k, _, ha, rfl⟩, hc⟩

theorem app_not_conv_s {f z : STerm} : ¬ Conv (.app f z) .s := fun h => by
  have := conv_s_iff.1 h
  cases this

theorem pres_LP {f : STerm} (hf : Pres f) : DD f → ∀ z, LP z →
    DD (.app f z) ∧ ∀ y, LP y → DD (.app (.app f z) y) := by
  induction hf with
  | hl ht =>
    intro hD z hz
    have h1 := DD_stableL hD ht.stable hz.DD
    exact ⟨h1, fun y hy => DD_stableL h1 (ht.app z).stable hy.DD⟩
  | s =>
    intro _ z hz
    have h1 := DD_stableL DD_s stable_s hz.DD
    exact ⟨h1, fun y hy => DD_stableL h1 (stable_Sb z) hy.DD⟩
  | @un x _ ih =>
    intro hD z hz
    have hDx : DD x := DD_cut hD (clt_app _ _).le
    refine ⟨DD_stableL hD (stable_Sb x) hz.DD, fun y hy => ?_⟩
    exact DD_conv (DD_heavy (ih hDx y hy).1
      (DD_of_Dω (light_prod (nf_Dω _ hy.lightL.nf) hz.lightL))
      (heavy_of_cold (light_cold_prod hz.lightL y))) (conv_redex x z y).symm
  | @bin x y' _ _ ihx ihy =>
    intro hD z hz
    have hDx : DD x := DD_head hD
    have hDy : DD y' := DD_cut hD (clt_app _ _).le
    have hc := conv_redex x y' z
    have hfz : DD (.app (.app (.app .s x) y') z) := by
      by_cases hl : Light (.app y' z)
      · rcases light_cases hl with hs | ⟨w0, hw0, hwc⟩
        · exact (app_not_conv_s hs).elim
        · exact DD_conv ((ihx hDx z hz).2 w0 hw0) ((conv_appR hwc.symm).trans hc.symm)
      · exact DD_conv (DD_heavy (ihx hDx z hz).1 (ihy hDy z hz).1 hl) hc.symm
    refine ⟨hfz, fun y hy => ?_⟩
    by_cases hxt : IsTower x
    · obtain ⟨h, rfl⟩ := hxt
      have hq0 : InV z := Or.inl hz
      have hq1 : InV (.app y' z) := by
        by_cases hyt : IsTower y'
        · obtain ⟨k, rfl⟩ := hyt
          cases k with
          | zero => exact Or.inr (Or.inl ⟨z, rfl, hz.PU⟩)
          | succ k => exact Or.inl ⟨k, z, hz.lightL, rfl⟩
        · have hd : ¬ Ready (.app y' z) := dull_of_wide2 hyt hz.wide
          exact Or.inr (Or.inr ⟨hd, wide_app hz.wide, (ihy hDy z hz).1, fun w hw =>
            ⟨heavy_of_hl (hl_of_dull hd hw.wide), (ihy hDy z hz).2 w hw⟩⟩)
      have hall := qseq_InV hq0 hq1
      exact dd_app_of_head (heval_tower h y' z) (hall h) (hall (h + 1)) y hy
    · have hd : ¬ Ready (.app x z) := fun hr => hxt ((ready_app_iff hz.wide).1 hr)
      have hl : HL (.app (.app (.app .s x) y') z) :=
        (hl_of_dull hd (wide_app hz.wide)).conv hc.symm
      exact DD_stableL hfz hl.stable hy.DD
  | @chp p q hp hq =>
    intro _ z hz
    have hB : B1 (.app p q) := .ch hp hq
    have h1 := DD_B1 hB hz.light
    exact ⟨h1, fun y hy => DD_stableL h1 (hl_of_dull hB.dull hz.wide).stable hy.DD⟩
  | zs m n =>
    intro _ z hz
    have hB : B2 (.app (Z m n) .s) := Or.inr ⟨(m, n), rfl⟩
    have h1 := DD_B2 hB hz.light
    exact ⟨h1, fun y hy => DD_stableL h1 (hl_of_dull (P_dull (m, n)) hz.wide).stable hy.DD⟩

theorem pres_S {f : STerm} (hf : Pres f) : DD f → DD (.app f .s) := by
  induction hf with
  | hl ht => intro hD; exact DD_stableL hD ht.stable DD_s
  | s => intro _; exact DD_stableL DD_s stable_s DD_s
  | @un x _ _ => intro hD; exact DD_stableL hD (stable_Sb x) DD_s
  | @bin x y' _ _ ihx ihy =>
    intro hD
    have hDx : DD (.app x .s) := ihx (DD_head hD)
    have hDy : DD (.app y' .s) := ihy (DD_cut hD (clt_app _ _).le)
    have hc := conv_redex x y' .s
    by_cases hl : Light (.app y' .s)
    · rcases light_cases hl with hs | ⟨w0, hw0, hwc⟩
      · exact (app_not_conv_s hs).elim
      · obtain ⟨p, hp, hpc⟩ := forestC (.app x .s)
        have h1 := (pres_LP hp (DD_conv hDx hpc) w0 hw0).1
        exact DD_conv h1 ((conv_app hpc.symm hwc.symm).trans hc.symm)
    · exact DD_conv (DD_heavy hDx hDy hl) hc.symm
  | @chp p q hp hq => intro _; exact DD_B1 (.ch hp hq) light_s
  | zs m n => intro _; exact DD_B2 (Or.inr ⟨(m, n), rfl⟩) light_s

theorem coverage : ∀ t : STerm, DD t
  | .s => DD_s
  | .app f z => by
    have hf := coverage f
    have hz := coverage z
    by_cases hl : Light z
    · obtain ⟨p, hp, hc⟩ := forestC f
      have hDp := DD_conv hf hc
      rcases light_cases hl with hs | ⟨z0, hz0, hzc⟩
      · exact DD_conv (pres_S hp hDp) (conv_app hc.symm hs.symm)
      · exact DD_conv (pres_LP hp hDp z0 hz0).1 (conv_app hc.symm hzc.symm)
    · exact DD_heavy hf hz hl

theorem hcov : ∀ t, (∃ n, D0 n t) ∨ ∃ n, D1 B1 B2 n t := fun t => Or.inr (coverage t)

theorem stageOK_final : StageOK (stg B1 B2) := stageOK_stg extrasOK hcov

theorem SD_wf_final : WellFounded SD := SD_wf_family extrasOK hcov

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem E_below {L L' V T1 T2 : STerm} (h1 : CLe L T1) (h2 : CLe L' T2) (hV1 : CLe V T1)
    (hV2 : CLe V T2) (hE : E L L') (h : CLe L V ∨ CLe L' V) : Conv L L' := by
  rcases h with h | h
  · rcases CLe.total h2 hV2 with h' | h'
    · exact E_chain h h' hE
    · exact E_chain (h.trans h') (CLe.refl _) hE
  · rcases CLe.total h1 hV1 with h' | h'
    · exact E_chain h' h hE
    · exact E_chain (CLe.refl _) (h.trans h') hE

theorem hist_conv_base {X f Z F : STerm} (hh : Hist X f Z F) (hc : Conv Z X) : Z = X ∧ F = f := by
  rcases hh.cases' with h | ⟨Z0, F0, A, B, h0, -, rfl, rfl⟩
  · exact h
  · exact (CLt.irrefl _ ((h0.le.trans_lt (clt_app B Z0)).trans_le ((CLe.refl _).conv_right hc))).elim

theorem hist_lt {X f Z F : STerm} (hh : Hist X f Z F) (hc : ¬ Conv Z X) : CLt X Z :=
  CLt_of_CLe_not_conv hh.le (fun h => hc h.symm)

theorem start_le {Ds Dr : STerm → Prop} (hdown : ∀ {p f : STerm}, CLe p f → Dr f → Dr p)
    {f X : STerm} (hX : Heavy X) (hDX : Dr X) (hfX : CLe f X) : StartE Ds Dr f X :=
  ⟨hX, hDX, hdown hfX hDX, Or.inr ⟨Or.inl hfX, fun c hc =>
    Or.inl ((clt_app .s c).le.trans ((prec_le hc).trans hfX))⟩⟩

theorem edgeP_and {Φ Ψ : STerm → STerm → Prop} (h1 : EdgeP Φ) (h2 : EdgeP Ψ) :
    EdgeP (fun g u => Φ g u ∧ Ψ g u) where
  conv := fun h hg hu => ⟨h1.conv h.1 hg hu, h2.conv h.2 hg hu⟩
  split := fun h hf => ⟨⟨(h1.split h.1 hf).1, (h2.split h.2 hf).1⟩,
    ⟨(h1.split h.1 hf).2, (h2.split h.2 hf).2⟩⟩

theorem edgeP_true : EdgeP (fun _ _ : STerm => True) where
  conv := fun _ _ _ => trivial
  split := fun _ _ => ⟨trivial, trivial⟩

theorem allE_true (b t : STerm) : AllE (fun _ _ : STerm => True) b t := fun _ _ _ _ => trivial

theorem allE_join {Φ Ψ : STerm → STerm → Prop} (hΦ : EdgeP Φ) (hΨ : EdgeP Ψ) {x1 q1 q2 : STerm}
    (h1 : Above x1 q1) (hA1 : AllE Φ x1 q1) (hA2 : AllE Ψ .s q2) (hc : Conv q1 q2) :
    ∃ x' q', Conv x' x1 ∧ Conv q' q1 ∧ Above x' q' ∧ AllE (fun g u => Φ g u ∧ Ψ g u) x' q' := by
  have hq2 : q2 ≠ .s := by
    rintro rfl
    have : CLt x1 .s := ⟨x1, q1, .refl _, hc, h1⟩
    exact CLt.irrefl _ ((S_le x1).trans_lt this)
  obtain ⟨c, r1, r2⟩ := conv_iff_join.1 hc
  obtain ⟨b', hb1, hb2, hb3⟩ := allE_star hΦ h1 hA1 r1
  have hs' : AllE Ψ .s c := by
    intro g u h3 _
    obtain ⟨s'', hs1, hs2, hs4⟩ := allE_star hΨ (above_s hq2) hA2 r2
    have e : s'' = .s := (nf_redStar' (a := .s) (fun b hb => by cases hb) hs1).symm
    subst e
    exact hs4 g u h3 (S_sufEq u)
  refine ⟨b', c, (conv_of_reflTransGen hb1).symm, (conv_of_reflTransGen r1).symm, hb2,
    fun g u h3 h4 => ⟨hb3 g u h3 h4, hs' g u h3 (S_sufEq u)⟩⟩

theorem expose_above {Φ : STerm → STerm → Prop} (hP : EdgeP Φ) {b t Y : STerm} (hb : Above b t)
    (hA : AllE Φ b t) (hbY : CLt b Y) (hYt : CLt Y t) :
    ∃ y t', Conv y Y ∧ Conv t' t ∧ Above y t' ∧ AllE Φ y t' := by
  obtain ⟨Y0, t0, hY0, ht0, hs⟩ := hYt.le
  obtain ⟨c, h1, h2⟩ := conv_iff_join.1 (ht0.trans (Conv.refl t))
  obtain ⟨Y1, hY1, hs1⟩ := down_red_star' hs h1
  obtain ⟨b', hb1, hb2, hb3⟩ := allE_star hP hb hA h2
  have hYY : Conv Y1 Y := (conv_of_reflTransGen hY1).symm.trans hY0
  have hbb : Conv b' b := (conv_of_reflTransGen hb1).symm
  have hct : Conv c t := (conv_of_reflTransGen h2).symm
  rcases sufEq_total hs1 (Or.inr hb2) with h | h
  · exact (CLt.irrefl _ (hbY.trans_le ((h.cle.conv_left hYY).conv_right hbb))).elim
  · refine ⟨Y1, c, hYY, hct, ?_, fun g u h3 h4 => hb3 g u h3 (h.trans h4)⟩
    rcases hs1 with e | h'
    · subst e
      exact (CLt.irrefl _ (hYt.trans_le ((CLe.refl t).conv_right (hct.symm.trans hYY)))).elim
    · exact h'

theorem clash_gen {Φ Ψ : STerm → STerm → Prop} (hΦ : EdgeP Φ) (hΨ : EdgeP Ψ)
    {x1 p1 x2 q1 P Q : STerm} (hp : Above x1 p1) (hq : Above x2 q1) (hA1 : AllE Φ x1 p1)
    (hA2 : AllE Ψ x2 q1) (hx : Conv x1 x2) (hP : Conv p1 P) (hQ : Conv q1 Q) (hE : E P Q)
    (hne : ¬ Conv P Q) :
    ∃ L L' W W', E L L' ∧ ¬ Conv L L' ∧ Conv W W' ∧ CLe (.app L W) P ∧
      CLe (.app L' W') Q ∧ Φ L W ∧ Ψ L' W' ∧ CLe x1 W := by
  obtain ⟨q2, hb2, hq2, hA2'⟩ := replace_allE hΨ hq hA2 hx.symm
  have hE' : E p1 q2 := (E_of_conv hP).trans' (hE.trans' (E_of_conv (hQ.symm.trans hq2)))
  have hne' : ¬ Conv p1 q2 := fun h => hne (hP.symm.trans (h.trans (hq2.symm.trans hQ)))
  obtain ⟨L, L', W, W', h1, h2, h3, -, h5, h6, h7, h8, h9⟩ :=
    clash_inv hΦ.split hΨ.split hp hb2 hA1 hA2' hE' hne'
  exact ⟨L, L', W, W', h1, h2, h3, h5.conv_right hP, h6.conv_right (hq2.symm.trans hQ), h7, h8, h9⟩

theorem imm_eq {A A' U T : STerm} (h1 : CLe (.app (.app .s A) U) T)
    (h2 : CLe (.app (.app .s A') U) T) : Conv A A' := by
  rcases CLe.total h1 h2 with h | h
  · exact (conv_Sxy_iff.1 (imm_succ (heval_lit A' U) (clt_app _ U) h)).1
  · exact (conv_Sxy_iff.1 (imm_succ (heval_lit A U) (clt_app _ U) h)).1.symm

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

section
variable {U : ℕ → STerm} {l : ℕ} {X g Zf Ff : STerm}

theorem visit (hU : USeq U l) {j : ℕ} (hj1 : 1 ≤ j) (hjl : j < l) (hX0 : CLe (U 0) X)
    (hXj : CLt X (U j)) :
    ∀ {Z F : STerm}, Hist X g Z F → CLe Z (U l) → CLe (U j) Z →
      ∃ Z1 F1, Hist X g Z1 F1 ∧ Hist Z1 F1 Z F ∧ Conv Z1 (U j) := by
  intro Z F hh
  induction hh with
  | nil => intro _ h; exact (CLt.irrefl _ (hXj.trans_le h)).elim
  | @step Z0 F0 A B h0 hp ih =>
    intro hZl hjZ
    by_cases h : CLe (U j) Z0
    · obtain ⟨Z1, F1, h1, h2, h3⟩ := ih ((clt_app B Z0).le.trans hZl) h
      exact ⟨Z1, F1, h1, h2.step hp, h3⟩
    · have hle : CLe Z0 (U j) := by
        rcases CLe.total hjZ (clt_app B Z0).le with h' | h'
        · exact (h h').elim
        · exact h'
      have hlt : CLt Z0 (U j) :=
        CLt_of_CLe_not_conv hle (fun e => h ((CLe.refl _).conv_right e.symm))
      by_cases hc : Conv (.app B Z0) (U j)
      · exact ⟨_, _, h0.step hp, .nil, hc⟩
      · exact (no_jump hU (hX0.trans h0.le) hj1 hjl hlt
          (CLt_of_CLe_not_conv hjZ (fun e => hc e.symm)) hZl).elim

def SyncState (U : ℕ → STerm) (X g Zf Ff : STerm) (j : ℕ) (Z F : STerm) : Prop :=
  Hist X g Z F ∧ Conv Z (U j) ∧ Hist Z F Zf Ff ∧ CLe (U (j - 1)) F ∧ CLe X F

theorem sync_init (hU : USeq U l) (hl : 2 ≤ l) (hX0 : CLe (U 0) X) (hX1 : CLt X (U 1))
    (hh : Hist X g Zf Ff) (hZf : Conv Zf (U l)) : ∃ Z F, SyncState U X g Zf Ff 1 Z F := by
  obtain ⟨Z1, F1, h1, h2, h3⟩ := visit hU le_rfl (by omega) hX0 hX1 hh
    ((CLe.refl _).conv_right hZf) ((hU.le (by omega) le_rfl).conv_right hZf.symm)
  rcases h1.cases' with ⟨rfl, -⟩ | ⟨Z0, F0, A, B, h0, -, rfl, rfl⟩
  · exact (CLt.irrefl _ (hX1.trans_le ((CLe.refl _).conv_right h3.symm))).elim
  · have hXF : CLe X (.app A Z0) := h0.le.trans (clt_app A Z0).le
    exact ⟨_, _, h1, h3, h2, hX0.trans hXF, hXF⟩

theorem sync_step (hU : USeq U l) {j : ℕ} (hj1 : 1 ≤ j) (hjl : j < l) (hZf : Conv Zf (U l))
    {Z F : STerm} (hs : SyncState U X g Zf Ff j Z F) :
    ∃ A D, Prec (.app (.app .s A) D) F ∧ Conv D (U (j - 1)) ∧
      SyncState U X g Zf Ff (j + 1) (.app D Z) (.app A Z) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  rcases h3.first with ⟨rfl, rfl⟩ | ⟨A, D, hp, hr⟩
  · have := (hU.step hjl).trans_le (hU.le (by omega) le_rfl)
    exact (CLt.irrefl _ (this.trans_le ((CLe.refl _).conv_right (hZf.symm.trans h2)))).elim
  · have hD := select hU hj1 hjl h2 h4 hp hr ((CLe.refl _).conv_right hZf)
      ((hU.le (by omega) le_rfl).conv_right hZf.symm)
    refine ⟨A, D, hp, hD, h1.step hp, (conv_app hD h2).trans (hU.rc j hj1 hjl).symm, hr, ?_,
      h1.le.trans (clt_app A Z).le⟩
    rw [Nat.add_sub_cancel]
    exact (clt_app A Z).le.conv_left h2

theorem sync_final (hZf : Conv Zf (U l)) {Z F : STerm} (hs : SyncState U X g Zf Ff l Z F) :
    Z = Zf ∧ F = Ff := by
  obtain ⟨-, h2, h3, -⟩ := hs
  obtain ⟨e1, e2⟩ := hist_conv_base h3 (hZf.trans h2.symm)
  exact ⟨e1.symm, e2.symm⟩

theorem sync_Q (hU : USeq U l) (hl : 2 ≤ l) (hX0 : CLe (U 0) X) (hX1 : CLt X (U 1))
    (hh : Hist X g Zf Ff) (hZf : Conv Zf (U l)) {Q : STerm → Prop}
    (hQ : ∀ c a, Prec (.app .s c) a → Q a → Q c)
    (h1 : ∀ Z F A D, SyncState U X g Zf Ff 1 Z F → Prec (.app (.app .s A) D) F →
      Conv D (U 0) → Q A) :
    ∃ P Z' F' D, Hist X g Z' F' ∧ Conv Z' (U (l - 1)) ∧ Prec (.app (.app .s P) D) F' ∧
      Conv D (U (l - 2)) ∧ Zf = .app D Z' ∧ Ff = .app P Z' ∧ Q P := by
  have key : ∀ j, 2 ≤ j → j ≤ l → ∃ Z F, SyncState U X g Zf Ff j Z F ∧
      ∃ P Z' F' D, Hist X g Z' F' ∧ Conv Z' (U (j - 1)) ∧ Prec (.app (.app .s P) D) F' ∧
        Conv D (U (j - 2)) ∧ Z = .app D Z' ∧ F = .app P Z' ∧ Q P := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨Z1, F1, hs1⟩ := sync_init hU hl hX0 hX1 hh hZf
      obtain ⟨A, D, hp, hD, hs2⟩ := sync_step hU le_rfl (by omega) hZf hs1
      exact ⟨_, _, hs2, A, Z1, F1, D, hs1.1, hs1.2.1, hp, hD, rfl, rfl, h1 _ _ _ _ hs1 hp hD⟩
    | succ j hj ih =>
      intro hjl
      obtain ⟨Z, F, hs, P, Z', F', D, -, hZ', -, -, rfl, rfl, hQP⟩ := ih (by omega)
      obtain ⟨A, D', hp, hD', hs2⟩ := sync_step hU (by omega) (by omega) hZf hs
      have hle : CLe (.app (.app .s A) Z') (.app P Z') :=
        (prec_le hp).conv_left (conv_appR (hD'.trans hZ'.symm))
      refine ⟨_, _, hs2, A, _, _, D', hs.1, ?_, hp, ?_, rfl, rfl,
        hQ A P (ray_Sa hle).prec hQP⟩
      · rw [Nat.add_sub_cancel]; exact hs.2.1
      · rw [show j + 1 - 2 = j - 1 by omega]; exact hD'
  obtain ⟨Z, F, hs, P, Z', F', D, h1', h2', h3', h4', rfl, rfl, h5'⟩ := key l hl le_rfl
  obtain ⟨e1, e2⟩ := sync_final hZf hs
  exact ⟨P, Z', F', D, h1', h2', h3', h4', e1.symm, e2.symm, h5'⟩

end

theorem sync_pair {U : ℕ → STerm} {l : ℕ} (hU : USeq U l) (hl : 2 ≤ l) {X g g' Zf Ff Zf' Ff' : STerm}
    (hX0 : CLt (U 0) X) (hX1 : CLt X (U 1)) (hh : Hist X g Zf Ff) (hZf : Conv Zf (U l))
    (hh' : Hist X g' Zf' Ff') (hZf' : Conv Zf' (U l)) : Conv Ff Ff' := by
  have key : ∀ j, 2 ≤ j → j ≤ l → ∃ Z F Z2 F2, SyncState U X g Zf Ff j Z F ∧
      SyncState U X g' Zf' Ff' j Z2 F2 ∧ Conv F F2 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨Z1, F1, hs1⟩ := sync_init hU hl hX0.le hX1 hh hZf
      obtain ⟨Z1', F1', hs1'⟩ := sync_init hU hl hX0.le hX1 hh' hZf'
      obtain ⟨A, D, hp, hD, hs2⟩ := sync_step hU le_rfl (by omega) hZf hs1
      obtain ⟨A', D', hp', hD', hs2'⟩ := sync_step hU le_rfl (by omega) hZf' hs1'
      have k1 : CLe (.app (.app .s A) (U 0)) X :=
        adj ((prec_le hp).conv_left (conv_appR hD)) hs1.2.2.2.2 hX0
      have k2 : CLe (.app (.app .s A') (U 0)) X :=
        adj ((prec_le hp').conv_left (conv_appR hD')) hs1'.2.2.2.2 hX0
      exact ⟨_, _, _, _, hs2, hs2', conv_app (imm_eq k1 k2) (hs1.2.1.trans hs1'.2.1.symm)⟩
    | succ j hj ih =>
      intro hjl
      obtain ⟨Z, F, Z2, F2, hs, hs', hc⟩ := ih (by omega)
      obtain ⟨A, D, hp, hD, hs2⟩ := sync_step hU (by omega) (by omega) hZf hs
      obtain ⟨A', D', hp', hD', hs2'⟩ := sync_step hU (by omega) (by omega) hZf' hs'
      have k1 : CLe (.app (.app .s A) (U (j - 1))) F := (prec_le hp).conv_left (conv_appR hD)
      have k2 : CLe (.app (.app .s A') (U (j - 1))) F :=
        ((prec_le hp').conv_left (conv_appR hD')).conv_right hc.symm
      exact ⟨_, _, _, _, hs2, hs2', conv_app (imm_eq k1 k2) (hs.2.1.trans hs'.2.1.symm)⟩
  obtain ⟨Z, F, Z2, F2, hs, hs', hc⟩ := key l hl le_rfl
  obtain ⟨-, e2⟩ := sync_final hZf hs
  obtain ⟨-, e2'⟩ := sync_final hZf' hs'
  rw [← e2, ← e2']
  exact hc

theorem tail_gen {X f : STerm} (hX : Heavy X) :
    ∀ {Z F : STerm}, Hist X f Z F → ∀ {A B : STerm}, Prec (.app (.app .s A) B) F → ¬ CLe A B →
      ¬ Conv Z X → ∃ (U : ℕ → STerm) (l : ℕ), USeq U l ∧ 2 ≤ l ∧ CLe (U 0) X ∧ CLt X (U 1) ∧
        Conv (U (l - 1)) Z ∧ Conv (U l) (.app B Z) := by
  intro Z F hh
  induction hh with
  | nil => intro _ _ _ _ h; exact (h (.refl _)).elim
  | @step Z0 F0 A0 B0 h0 hp0 ih =>
    intro A B hp hun hZX
    have hXZ : CLt X (.app B0 Z0) := hist_lt (h0.step hp0) hZX
    rcases tail_step hX h0 hp0 hp hun with ⟨hBX, -⟩ | ⟨hBZ, hXZ0, hun0⟩
    · let U : ℕ → STerm := fun i => match i with
        | 0 => B
        | 1 => .app B0 Z0
        | _ => .app B (.app B0 Z0)
      refine ⟨U, 2, ⟨fun j hj1 hjl => ?_, hBX.trans_lt hXZ⟩, le_rfl, hBX, hXZ, .refl _, .refl _⟩
      obtain rfl : j = 1 := by omega
      exact .refl _
    · obtain ⟨U, l, hU, hl, h1, h2, h3, h4⟩ :=
        ih hp0 hun0 (fun e => CLt.irrefl _ (hXZ0.trans_le ((CLe.refl _).conv_right e)))
      let U' : ℕ → STerm := fun i => if i = l + 1 then .app B (.app B0 Z0) else U i
      have hU' : ∀ i, i ≠ l + 1 → U' i = U i := fun i hi => by simp [U', hi]
      have hl1 : U' (l + 1) = .app B (.app B0 Z0) := by simp [U']
      refine ⟨U', l + 1, ⟨fun j hj1 hjl => ?_, ?_⟩, by omega, ?_, ?_, ?_, ?_⟩
      · by_cases hjl' : j < l
        · rw [hU' (j + 1) (by omega), hU' (j - 1) (by omega), hU' j (by omega)]
          exact hU.rc j hj1 hjl'
        · obtain rfl : j = l := by omega
          rw [hl1, hU' (j - 1) (by omega), hU' j (by omega)]
          exact conv_app (hBZ.trans h3.symm) h4.symm
      · rw [hU' 0 (by omega), hU' 1 (by omega)]; exact hU.first
      · rw [hU' 0 (by omega)]; exact h1
      · rw [hU' 1 (by omega)]; exact h2
      · rw [show l + 1 - 1 = l by omega, hU' l (by omega)]; exact h4
      · rw [hl1]; exact .refl _

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

noncomputable def lm (t : STerm) := lam (stg B1 B2) t

theorem lm_le {p f : STerm} (h : Prec p f) : lm p ≤ lm f := lam_le stageOK_final h

theorem lm_un {c f : STerm} (h : Prec (.app .s c) f) : lm c < lm f := lam_lt_unary stageOK_final h

theorem lm_unord {a b f : STerm} (h : Prec (.app (.app .s a) b) f) (hab : ¬ CLe a b) :
    lm a < lm f := lam_lt_unord stageOK_final h hab

theorem lm_fst {a b f : STerm} (h : Prec (.app (.app .s a) b) f) : lm a ≤ lm f := by
  by_cases hab : CLe a b
  · exact lm_le (prec_fst h hab)
  · exact (lm_unord h hab).le

theorem first_sel {X g Z F A : STerm} (hh : Hist X g Z F) (hZ : ¬ Conv Z X)
    (hA : CLe (.app (.app .s A) X) F) :
    ∃ A0 B0, Prec (.app (.app .s A0) B0) g ∧ (Prec (.app .s A) A0 ∨ Prec (.app .s A) B0) := by
  rcases hh.first with ⟨rfl, rfl⟩ | ⟨A0, B0, hp, hr⟩
  · exact (hZ (.refl _)).elim
  · refine ⟨A0, B0, hp, ?_⟩
    by_cases hc : Conv Z (.app B0 X)
    · obtain ⟨rfl, rfl⟩ := hist_conv_base hr hc
      exact Or.inl (ray_Sa hA).prec
    · rcases hr.cases' with ⟨rfl, rfl⟩ | ⟨Z'', F'', A', B', h'', -, rfl, rfl⟩
      · exact (hc (.refl _)).elim
      · have hBF : CLe (.app B0 X) (.app A' Z'') := h''.le.trans (clt_app _ _).le
        exact Or.inr (ray_Sa (adj hA hBF (clt_app B0 X))).prec

theorem first_lam {X g Z F A : STerm} (hh : Hist X g Z F) (hZ : ¬ Conv Z X)
    (hA : CLe (.app (.app .s A) X) F) : lm A < lm g := by
  obtain ⟨A0, B0, hp, h⟩ := first_sel hh hZ hA
  rcases h with h | h
  · exact (lm_un h).trans_le (lm_fst hp)
  · exact (lm_un h).trans_le (lm_le (prec_snd hp))

def TailOut (X f g L L' : STerm) (Qf Qg : STerm → Prop) : Prop :=
  ∃ V V' P P' Fv Fv' D D', Hist X f V Fv ∧ Prec (.app (.app .s P) D) Fv ∧ CLe D V ∧ Qf P ∧
    Hist X g V' Fv' ∧ Prec (.app (.app .s P') D') Fv' ∧ CLe D' V' ∧ Qg P' ∧ Conv V V' ∧
    CLt V L ∧ CLe L (.app P V) ∧ CLt V L' ∧ CLe L' (.app P' V)

theorem TailOut.swap {X f g L L' : STerm} {Qf Qg : STerm → Prop} (h : TailOut X f g L L' Qf Qg) :
    TailOut X g f L' L Qg Qf := by
  obtain ⟨V, V', P, P', Fv, Fv', D, D', h1, h2, h3, h4, h5, h6, h7, h8, hc, h9, h10, h11, h12⟩ := h
  exact ⟨V', V, P', P, Fv', Fv, D', D, h5, h6, h7, h8, h1, h2, h3, h4, hc.symm,
    (cle_of_conv hc).trans_lt h11, h12.conv_right (conv_appR hc),
    (cle_of_conv hc).trans_lt h9, h10.conv_right (conv_appR hc)⟩

def SelOK (X f : STerm) (Q : STerm → Prop) : Prop :=
  (∀ c a, Prec (.app .s c) a → Q a → Q c) ∧
    ∀ Z F A, Hist X f Z F → ¬ Conv Z X → CLe (.app (.app .s A) X) F → Q A

theorem tail_case {X f g Zp Fp A0 B0 Z' F' L L' : STerm} (hX : Heavy X) {Qf Qg : STerm → Prop}
    (sf : SelOK X f Qf) (sg : SelOK X g Qg)
    (hp : Hist X f Zp Fp) (hpp : Prec (.app (.app .s A0) B0) Fp) (hun : ¬ CLe A0 B0)
    (hZp : ¬ Conv Zp X) (hL : Prec L (.app A0 Zp)) (h2 : Hist X g Z' F') (hL' : Prec L' F')
    (hZZ : Conv (.app B0 Zp) Z') (hE : E L L') (hne : ¬ Conv L L') : TailOut X f g L L' Qf Qg := by
  obtain ⟨U, l, hU, hl, h0, h1, -, h4⟩ := tail_gen hX hp hpp hun hZp
  have h1' : Hist X f (.app B0 Zp) (.app A0 Zp) := hp.step hpp
  have hZl : Conv (.app B0 Zp) (U l) := h4.symm
  have hZl' : Conv Z' (U l) := hZZ.symm.trans hZl
  by_cases hU0 : Conv (U 0) X
  · have mk : ∀ {f Zf Ff : STerm} {Q : STerm → Prop}, SelOK X f Q → Hist X f Zf Ff →
        Conv Zf (U l) → ∃ P Z0 F0 D, Hist X f Z0 F0 ∧ Conv Z0 (U (l - 1)) ∧
          Prec (.app (.app .s P) D) F0 ∧ Conv D (U (l - 2)) ∧ Zf = .app D Z0 ∧
          Ff = .app P Z0 ∧ Q P := by
      intro f Zf Ff Q s hh hc
      refine sync_Q hU hl h0 h1 hh hc s.1 fun Z F A D hs hpd hD => s.2 Z F A hs.1 ?_ ?_
      · exact fun e => CLt.irrefl _ (h1.trans_le ((CLe.refl _).conv_right (hs.2.1.symm.trans e)))
      · exact (prec_le hpd).conv_left (conv_appR (hD.trans hU0))
    obtain ⟨P, V, Fv, D, hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩ := mk sf h1' hZl
    obtain ⟨P', V', Fv', D', hw1, hw2, hw3, hw4, -, hw6, hw7⟩ := mk sg h2 hZl'
    have hVV : Conv V V' := hv2.trans hw2.symm
    have hDV : ∀ {D V : STerm}, Conv D (U (l - 2)) → Conv V (U (l - 1)) → CLe D V :=
      fun hD hV => ((hU.le (by omega : l - 2 ≤ l - 1) (by omega)).conv_left hD.symm).conv_right
        hV.symm
    rw [hv6] at hL
    rw [hw6] at hL'
    have k1 : CLe L (.app P V) := prec_le hL
    have k2 : CLe L' (.app P' V) := (prec_le hL').conv_right (conv_appR hVV.symm)
    have hb : ¬ (CLe L V ∨ CLe L' V) := fun h =>
      hne (E_below k1 k2 (clt_app _ _).le (clt_app _ _).le hE h)
    have lt : ∀ {M Q : STerm}, CLe M (.app Q V) → ¬ CLe M V → CLt V M := fun hM hn => by
      rcases CLe.total hM (clt_app _ V).le with h | h
      · exact (hn h).elim
      · exact CLt_of_CLe_not_conv h (fun e => hn ((CLe.refl _).conv_right e.symm))
    exact ⟨V, V', P, P', Fv, Fv', D, D', hv1, hv3, hDV hv4 hv2, hv7, hw1, hw3, hDV hw4 hw2, hw7,
      hVV, lt k1 (fun h => hb (Or.inl h)), k1, lt k2 (fun h => hb (Or.inr h)), k2⟩
  · have hlt : CLt (U 0) X := CLt_of_CLe_not_conv h0 hU0
    have hc := sync_pair hU hl hlt h1 h1' hZl h2 hZl'
    exact (hne (E_chain (prec_le hL) ((prec_le hL').conv_right hc.symm) hE)).elim

def StepOut (X f g L L' : STerm) : Prop :=
  ∃ f' g', InM X f' L ∧ InM X g' L' ∧ CLt X L ∧ CLt X L' ∧
    (f' = f ∨ ∃ B, Prec (.app (.app .s f') B) f ∧ ¬ CLe f' B) ∧
    (g' = g ∨ ∃ B, Prec (.app (.app .s g') B) g ∧ ¬ CLe g' B) ∧
    ((∃ B, Prec (.app (.app .s f') B) f ∧ ¬ CLe f' B) ∨
      ∃ B, Prec (.app (.app .s g') B) g ∧ ¬ CLe g' B)

theorem incone_conv {W W' P : STerm} (h : InCone W P) (hc : Conv W W') : InCone W' P := by
  rcases h with h | ⟨d, c, z, h1, h2, h3⟩
  · exact Or.inl (h.conv_right hc)
  · exact Or.inr ⟨d, c, z, h1, h2.conv_right hc, h3⟩

theorem common_descent {X f g Z F Z' F' L L' : STerm} (hX : Heavy X) {Qf Qg : STerm → Prop}
    (sf : SelOK X f Qf) (sg : SelOK X g Qg)
    (h1 : Hist X f Z F) (hL : Prec L F) (h2 : Hist X g Z' F') (hL' : Prec L' F')
    (hZZ : Conv Z Z') (hXZ : CLt X Z) (hE : E L L') (hne : ¬ Conv L L') :
    TailOut X f g L L' Qf Qg ∨ StepOut X f g L L' := by
  rcases h1.cases' with ⟨rfl, -⟩ | ⟨Zp, Fp, A0, B0, hp, hpp, rfl, rfl⟩
  · exact (CLt.irrefl _ hXZ).elim
  rcases h2.cases' with ⟨rfl, -⟩ | ⟨Zq, Fq, A1, B1, hq, hqq, rfl, rfl⟩
  · exact (CLt.irrefl _ (hXZ.trans_le ((CLe.refl _).conv_right hZZ))).elim
  by_cases t1 : ¬ CLe A0 B0 ∧ ¬ Conv Zp X
  · exact Or.inl (tail_case hX sf sg hp hpp t1.1 t1.2 hL (h2) hL' hZZ hE hne)
  by_cases t2 : ¬ CLe A1 B1 ∧ ¬ Conv Zq X
  · exact Or.inl (tail_case hX sg sf hq hqq t2.1 t2.2 hL' h1 hL hZZ.symm hE.symm'
      (fun h => hne h.symm)).swap
  have k1 : CLe L (.app A0 Zp) := prec_le hL
  have k2 : CLe L' (.app A1 Zq) := prec_le hL'
  have kX1 : CLe X (.app A0 Zp) := hp.le.trans (clt_app _ _).le
  have kX2 : CLe X (.app A1 Zq) := hq.le.trans (clt_app _ _).le
  have hb : ¬ (CLe L X ∨ CLe L' X) := fun h => hne (E_below k1 k2 kX1 kX2 hE h)
  have lt : ∀ {M T : STerm}, CLe M T → CLe X T → ¬ CLe M X → CLt X M := fun hM hXT hn => by
    rcases CLe.total hM hXT with h | h
    · exact (hn h).elim
    · exact CLt_of_CLe_not_conv h (fun e => hn ((CLe.refl _).conv_right e.symm))
  have hXL := lt k1 kX1 (fun h => hb (Or.inl h))
  have hXL' := lt k2 kX2 (fun h => hb (Or.inr h))
  by_cases u0 : CLe A0 B0
  · by_cases u1 : CLe A1 B1
    · exfalso
      have c1 := (origin_last hp hpp u0 hL).1
      have c2 := incone_conv (origin_last hq hqq u1 hL').1 hZZ.symm
      exact hne (cone c1 c2 hE)
    · have zq : Conv Zq X := by by_contra h; exact t2 ⟨u1, h⟩
      obtain ⟨rfl, rfl⟩ := hist_conv_base hq zq
      refine Or.inr ⟨f, A1, (origin_last hp hpp u0 hL).2 hXL.le,
        ⟨Zq, A1, A1, .nil, Prec.refl' (.refl _), hXL'.le, k2⟩, hXL, hXL', Or.inl rfl,
        Or.inr ⟨B1, hqq, u1⟩, Or.inr ⟨B1, hqq, u1⟩⟩
  · have zp : Conv Zp X := by by_contra h; exact t1 ⟨u0, h⟩
    obtain ⟨rfl, rfl⟩ := hist_conv_base hp zp
    have hf' : InM Zp A0 L := ⟨Zp, A0, A0, .nil, Prec.refl' (.refl _), hXL.le, k1⟩
    by_cases u1 : CLe A1 B1
    · exact Or.inr ⟨A0, g, hf', (origin_last hq hqq u1 hL').2 hXL'.le, hXL, hXL',
        Or.inr ⟨B0, hpp, u0⟩, Or.inl rfl, Or.inl ⟨B0, hpp, u0⟩⟩
    · have zq : Conv Zq Zp := by by_contra h; exact t2 ⟨u1, h⟩
      obtain ⟨rfl, rfl⟩ := hist_conv_base hq zq
      exact Or.inr ⟨A0, A1, hf', ⟨Zq, A1, A1, .nil, Prec.refl' (.refl _), hXL'.le, k2⟩, hXL,
        hXL', Or.inr ⟨B0, hpp, u0⟩, Or.inr ⟨B1, hqq, u1⟩, Or.inl ⟨B0, hpp, u0⟩⟩

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

def PairLt (p q : STerm × STerm) : Prop :=
  lm p.1 ≤ lm q.1 ∧ lm p.2 ≤ lm q.2 ∧ (lm p.1 < lm q.1 ∨ lm p.2 < lm q.2)

theorem pairLt_wf : WellFounded PairLt := by
  have h : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) (fun p : STerm × STerm => (lm p.1, lm p.2))) :=
    InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
  refine Subrelation.wf (fun {p q} hpq => ?_) h
  obtain ⟨h1, h2, h3⟩ := hpq
  rcases lt_or_eq_of_le h1 with h1 | h1
  · exact Prod.Lex.left _ _ h1
  · rcases h3 with h3 | h3
    · exact absurd h1 (ne_of_lt h3)
    · show Prod.Lex _ _ (lm p.1, lm p.2) (lm q.1, lm q.2)
      rw [h1]
      exact Prod.Lex.right _ h3

theorem selLam (X f : STerm) : SelOK X f (fun A => lm A < lm f) :=
  ⟨fun _ _ h ha => (lm_un h).trans ha, fun _ _ _ hh hZ hA => first_lam hh hZ hA⟩

theorem selDs {Ds : STerm → Prop} (sP : StageP Ds) {X f : STerm} (hf : Ds f) : SelOK X f Ds := by
  have cl : ∀ c a, Prec (.app .s c) a → Ds a → Ds c := fun c a h ha =>
    sP.down (clt_app .s c).le (sP.down (prec_le h) ha)
  refine ⟨cl, fun Z F A hh hZ hA => ?_⟩
  obtain ⟨A0, B0, hp, h⟩ := first_sel hh hZ hA
  rcases h with h | h
  · exact cl _ _ h (sP.head' hp hf)
  · exact cl _ _ h (sP.down (prec_le (prec_snd hp)) hf)

theorem selAnd {X f : STerm} {Q1 Q2 : STerm → Prop} (h1 : SelOK X f Q1) (h2 : SelOK X f Q2) :
    SelOK X f (fun A => Q1 A ∧ Q2 A) :=
  ⟨fun c a h ha => ⟨h1.1 c a h ha.1, h2.1 c a h ha.2⟩,
    fun Z F A hh hZ hA => ⟨h1.2 Z F A hh hZ hA, h2.2 Z F A hh hZ hA⟩⟩

def HClash (X f g : STerm) (R : STerm → Prop) : Prop :=
  ∃ L L' Z F Z' F', Hist X f Z F ∧ Prec L F ∧ Hist X g Z' F' ∧ Prec L' F' ∧ Conv Z Z' ∧ R L' ∧
    E L L' ∧ ¬ Conv L L'

theorem orig_hist {X f L W : STerm} (h : Orig X f L W) : ∃ Z F, Hist X f Z F ∧ Prec L F ∧ Conv Z W :=
  h

theorem reclash {X f g P Q : STerm} (hP : InM X f P) (hQ : InM X g Q) (hXP : CLt X P)
    (hXQ : CLt X Q) (hE : E P Q) (hne : ¬ Conv P Q) : HClash X f g (fun _ => True) := by
  obtain ⟨L, L', W, W', h1, h2, h3, -, -, -, h7, h8, -⟩ := clash_M hP hQ hXP hXQ hE hne
  obtain ⟨Z, F, k1, k2, k3⟩ := h7
  obtain ⟨Z', F', k4, k5, k6⟩ := h8
  exact ⟨L, L', Z, F, Z', F', k1, k2, k4, k5, k3.trans (h3.trans k6.symm), trivial, h1, h2⟩

theorem inM_nil {V P L : STerm} (h1 : CLt V L) (h2 : CLe L (.app P V)) : InM V P L :=
  ⟨V, P, P, .nil, Prec.refl' (.refl _), h1.le, h2⟩

theorem step_le {f f' : STerm} (h : f' = f ∨ ∃ B, Prec (.app (.app .s f') B) f ∧ ¬ CLe f' B) :
    lm f' ≤ lm f := by
  rcases h with rfl | ⟨B, hp, hun⟩
  · exact le_rfl
  · exact (lm_unord hp hun).le

theorem mode_driver {Inv Done : STerm → STerm → STerm → Prop} {R : STerm → Prop}
    {Qf Qg : STerm → STerm → STerm → STerm → Prop}
    (hH : ∀ {X f g}, Inv X f g → Heavy X)
    (hsf : ∀ {X f g}, Inv X f g → SelOK X f (Qf X f g))
    (hsg : ∀ {X f g}, Inv X f g → SelOK X g (Qg X f g))
    (hQf : ∀ {X f g A}, Qf X f g A → lm A < lm f) (hQg : ∀ {X f g A}, Qg X f g A → lm A < lm g)
    (hbase : ∀ {X f g L L'}, Inv X f g → Prec L f → Prec L' g → R L' → E L L' → ¬ Conv L L' →
      False)
    (htail : ∀ {X f g V V' P P' Fv Fv' D D'}, Inv X f g → Hist X f V Fv →
      Prec (.app (.app .s P) D) Fv → CLe D V → Qf X f g P → Hist X g V' Fv' →
      Prec (.app (.app .s P') D') Fv' → CLe D' V' → Qg X f g P' → Conv V V' →
      Inv V P P' ∨ Done V P P')
    (hstep : ∀ {X f g f' g'}, Inv X f g →
      (f' = f ∨ ∃ B, Prec (.app (.app .s f') B) f ∧ ¬ CLe f' B) →
      (g' = g ∨ ∃ B, Prec (.app (.app .s g') B) g ∧ ¬ CLe g' B) → Inv X f' g' ∨ Done X f' g')
    (hdone : ∀ {X f g}, Done X f g → ¬ HClash X f g R)
    (hre : ∀ {X f g P Q}, InM X f P → InM X g Q → CLt X P → CLt X Q → R Q → E P Q →
      ¬ Conv P Q → HClash X f g R) :
    ∀ X f g, Inv X f g → ¬ HClash X f g R := by
  suffices H : ∀ p : STerm × STerm, ∀ X, Inv X p.1 p.2 → ¬ HClash X p.1 p.2 R by
    exact fun X f g h => H (f, g) X h
  intro p
  refine WellFounded.induction (C := fun p : STerm × STerm => ∀ X, Inv X p.1 p.2 → ¬ HClash X p.1 p.2 R)
    pairLt_wf p ?_
  rintro ⟨f, g⟩ ih X hI ⟨L, L', Z, F, Z', F', h1, hL, h2, hL', hZZ, hR, hE, hne⟩
  by_cases hZX : Conv Z X
  · obtain ⟨rfl, rfl⟩ := hist_conv_base h1 hZX
    obtain ⟨rfl, rfl⟩ := hist_conv_base h2 (hZZ.symm.trans hZX)
    exact hbase hI hL hL' hR hE hne
  rcases common_descent (hH hI) (hsf hI) (hsg hI) h1 hL h2 hL' hZZ (hist_lt h1 hZX) hE hne with
    ht | hs
  · obtain ⟨V, V', P, P', Fv, Fv', D, D', k1, k2, k3, k4, k5, k6, k7, k8, hc, k9, k10, k11, k12⟩ :=
      ht
    have hP := inM_nil k9 k10
    have hP' := inM_nil k11 k12
    rcases htail hI k1 k2 k3 k4 k5 k6 k7 k8 hc with hI' | hD
    · exact ih (P, P') ⟨(hQf k4).le, (hQg k8).le, Or.inl (hQf k4)⟩ V hI'
        (hre hP hP' k9 k11 hR hE hne)
    · exact hdone hD (hre hP hP' k9 k11 hR hE hne)
  · obtain ⟨f', g', k1, k2, k3, k4, k5, k6, k7⟩ := hs
    have hlt : PairLt (f', g') (f, g) := by
      refine ⟨step_le k5, step_le k6, ?_⟩
      rcases k7 with ⟨B, hp, hun⟩ | ⟨B, hp, hun⟩
      · exact Or.inl (lm_unord hp hun)
      · exact Or.inr (lm_unord hp hun)
    rcases hstep hI k5 k6 with hI' | hD
    · exact ih (f', g') hlt X hI' (hre k1 k2 k3 k4 hR hE hne)
    · exact hdone hD (hre k1 k2 k3 k4 hR hE hne)

theorem modeI {Ds : STerm → Prop} (sP : StageP Ds)
    (OH : ∀ P Q, Ds P → Ds Q → E P Q → Conv P Q) :
    ∀ X f g, Heavy X ∧ Ds f ∧ Ds g → ¬ HClash X f g (fun _ => True) := by
  refine mode_driver (Done := fun _ _ _ => False)
    (Qf := fun _ f _ A => lm A < lm f ∧ Ds A) (Qg := fun _ _ g A => lm A < lm g ∧ Ds A)
    (fun h => h.1) (fun h => selAnd (selLam _ _) (selDs sP h.2.1))
    (fun h => selAnd (selLam _ _) (selDs sP h.2.2)) (fun h => h.1) (fun h => h.1) ?_ ?_ ?_
    (fun h => h.elim) (fun hP hQ hXP hXQ _ hE hne => reclash hP hQ hXP hXQ hE hne)
  · intro X f g L L' hI hL hL' _ hE hne
    exact hne (OH _ _ (sP.down (prec_le hL) hI.2.1) (sP.down (prec_le hL') hI.2.2) hE)
  · intro X f g V V' P P' Fv Fv' D D' hI k1 _ _ k4 _ _ _ k8 _
    exact Or.inl ⟨heavy_up hI.1 k1.le, k4.2, k8.2⟩
  · intro X f g f' g' hI k1 k2
    refine Or.inl ⟨hI.1, ?_, ?_⟩
    · rcases k1 with rfl | ⟨B, hp, -⟩
      · exact hI.2.1
      · exact sP.head' hp hI.2.1
    · rcases k2 with rfl | ⟨B, hp, -⟩
      · exact hI.2.2
      · exact sP.head' hp hI.2.2

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

structure SStage (Ds Dr : STerm → Prop) (Φ : STerm → STerm → Prop) : Prop where
  H : FiltHyp Ds Dr
  sP : StageP Ds
  rP : StageP Dr
  I : ∀ {t}, Dr t → IUn Ds Dr t
  eP : EdgeP Φ
  read : ∀ {g u}, Φ g u → Ds g ∨ ∃ f X, StartE Ds Dr f X ∧ Orig X f g u
  coef : ∀ {g u}, Φ g u → Dr g
  path : ∀ {t}, Dr t → ∃ t', Conv t t' ∧ AllE Φ .s t'

section
variable {Ds Dn Dt Dm : STerm → Prop} {Φn Φm : STerm → STerm → Prop}

theorem startE_base {Ds Dr : STerm → Prop} (rP : StageP Dr) {f V V' : STerm}
    (h : StartE Ds Dr f V') (hc : Conv V' V) : StartE Ds Dr f V := by
  obtain ⟨hV, hDV, hDf, h⟩ := h
  have k : CLe V' V := (CLe.refl V').conv_right hc
  refine ⟨heavy_up hV k, rP.down (cle_of_conv hc) hDV, hDf, ?_⟩
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨lam_mono k h1, fun c hc' => ?_⟩
    rcases h2 c hc' with h | h | ⟨h3, h4, h5⟩
    · exact Or.inl (h.trans k)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨lam_mono k h3, h4, h5⟩)

theorem hist_end_SE {Φ : STerm → STerm → Prop} (S : SStage Ds Dn Φ) {X f V Fv P D : STerm}
    (hs : StartE Ds Dn f X) (hh : Hist X f V Fv) (hp : Prec (.app (.app .s P) D) Fv)
    (hDV : CLe D V) : StartE Ds Dn P V := by
  have hIX := S.I hs.2.1
  have hIf := S.I hs.2.2.1
  by_cases hPD : CLe P D
  · have hi := hist_inv S.H hs hIX hIf hh
    exact start_le S.rP.down hi.2.2.2.2.1 hi.1 (hPD.trans hDV)
  · exact (hist_unord S.H hs hIX hIf hh hp hPD).1

theorem step_SE {Φ : STerm → STerm → Prop} (S : SStage Ds Dn Φ) {X f f' : STerm}
    (hs : StartE Ds Dn f X) (h : f' = f ∨ ∃ B, Prec (.app (.app .s f') B) f ∧ ¬ CLe f' B) :
    StartE Ds Dn f' X := by
  rcases h with rfl | ⟨B, hp, hun⟩
  · exact hs
  · exact (hist_unord S.H hs (S.I hs.2.1) (S.I hs.2.2.1) .nil hp hun).1

theorem modeIII (Sn : SStage Ds Dn Φn) (Sm : SStage Dt Dm Φm)
    (OHsm : ∀ P Q, Ds P → Dm Q → E P Q → Conv P Q) (OHnt : ∀ P Q, Dn P → Dt Q → E P Q → Conv P Q) :
    ∀ X f g, StartE Ds Dn f X ∧ StartE Dt Dm g X → ¬ HClash X f g (fun _ => True) := by
  refine mode_driver (Done := fun _ _ _ => False)
    (Qf := fun _ f _ A => lm A < lm f) (Qg := fun _ _ g A => lm A < lm g)
    (fun h => h.1.1) (fun _ => selLam _ _) (fun _ => selLam _ _) id id ?_ ?_ ?_
    (fun h => h.elim) (fun hP hQ hXP hXQ _ hE hne => reclash hP hQ hXP hXQ hE hne)
  · intro X f g L L' ⟨hf, hg⟩ hL hL' _ hE hne
    rcases hf.2.2.2 with h | ⟨h1, -⟩
    · exact hne (OHsm _ _ (Sn.sP.down (prec_le hL) h) (Sm.rP.down (prec_le hL') hg.2.2.1) hE)
    rcases hg.2.2.2 with h' | ⟨h2, -⟩
    · exact hne (OHnt _ _ (Sn.rP.down (prec_le hL) hf.2.2.1) (Sm.sP.down (prec_le hL') h') hE)
    exact hne (cone (lam_cone (lam_down h1 (prec_le hL))) (lam_cone (lam_down h2 (prec_le hL'))) hE)
  · intro X f g V V' P P' Fv Fv' D D' ⟨hf, hg⟩ k1 k2 k3 _ k5 k6 k7 _ hc
    exact Or.inl ⟨hist_end_SE Sn hf k1 k2 k3,
      startE_base Sm.rP (hist_end_SE Sm hg k5 k6 k7) hc.symm⟩
  · intro X f g f' g' ⟨hf, hg⟩ k1 k2
    exact Or.inl ⟨step_SE Sn hf k1, step_SE Sm hg k2⟩

theorem not_hclash_mono {X f g : STerm} {R R' : STerm → Prop} (h : ¬ HClash X f g R)
    (hR : ∀ t, R' t → R t) : ¬ HClash X f g R' := by
  rintro ⟨L, L', Z, F, Z', F', h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact h ⟨L, L', Z, F, Z', F', h1, h2, h3, h4, h5, hR _ h6, h7, h8⟩

theorem selLD {Φ : STerm → STerm → Prop} (S : SStage Ds Dn Φ) {X g : STerm} (hgl : InLam X g)
    (hgD : Dn g) : SelOK X g (fun A => Ds A ∨ (InLam X A ∧ Dn A)) := by
  have cl : ∀ c a, Prec (.app .s c) a → (Ds a ∨ (InLam X a ∧ Dn a)) →
      (Ds c ∨ (InLam X c ∧ Dn c)) := by
    intro c a h ha
    have hca : CLe c a := (clt_app .s c).le.trans (prec_le h)
    rcases ha with ha | ⟨h1, h2⟩
    · exact Or.inl (S.sP.down hca ha)
    · exact Or.inr ⟨lam_down h1 hca, S.rP.down hca h2⟩
  refine ⟨cl, fun Z F A hh hZ hA => ?_⟩
  obtain ⟨A0, B0, hp, h⟩ := first_sel hh hZ hA
  have hB0 : CLe B0 g := prec_le (prec_snd hp)
  have qB : Ds B0 ∨ (InLam X B0 ∧ Dn B0) := Or.inr ⟨lam_down hgl hB0, S.rP.down hB0 hgD⟩
  have qA : Ds A0 ∨ (InLam X A0 ∧ Dn A0) := by
    by_cases hab : CLe A0 B0
    · exact Or.inr ⟨lam_down hgl (hab.trans hB0), S.rP.down (hab.trans hB0) hgD⟩
    · rcases S.I hgD A0 B0 (prec_le hp) hab with h1 | ⟨h1, h2, -⟩
      · exact Or.inl h1
      · exact Or.inr ⟨lam_trans (lam_down hgl hB0) h1, h2⟩
  rcases h with h | h
  · exact cl _ _ h qA
  · exact cl _ _ h qB

theorem reclash_path {Φ : STerm → STerm → Prop} (Sm : SStage Dt Dm Φ) {X f g P Q : STerm}
    (hP : InM X f P) (hQ : InM X g Q) (hXP : CLt X P) (hXQ : CLt X Q) (hDQ : Dm Q) (hE : E P Q)
    (hne : ¬ Conv P Q) : HClash X f g Dm := by
  obtain ⟨x1, p1, hx1, hp1, ha1, hA1⟩ := origin_path hP hXP
  obtain ⟨x2, q1, hx2, hq1, ha2, hA2⟩ := origin_path hQ hXQ
  obtain ⟨q3, hq3, hA3⟩ := Sm.path hDQ
  obtain ⟨x', q', hx', hq', ha', hA'⟩ :=
    allE_join (orig_edgeP X g) Sm.eP ha2 hA2 hA3 (hq1.trans hq3)
  obtain ⟨L, L', W, W', h1, h2, h3, -, -, h6, h7, -⟩ :=
    clash_gen (orig_edgeP X f) (edgeP_and (orig_edgeP X g) Sm.eP) ha1 ha' hA1 hA'
      (hx1.trans (hx2.symm.trans hx'.symm)) hp1 (hq'.trans hq1) hE hne
  obtain ⟨Z, F, k1, k2, k3⟩ := h6
  obtain ⟨Z', F', k4, k5, k6⟩ := h7.1
  exact ⟨L, L', Z, F, Z', F', k1, k2, k4, k5, k3.trans (h3.trans k6.symm), Sm.coef h7.2, h1, h2⟩

theorem modeII (Sn : SStage Ds Dn Φn) (Sm : SStage Dt Dm Φm)
    (OHss : ∀ P Q, Ds P → Ds Q → E P Q → Conv P Q) (OHsm : ∀ P Q, Ds P → Dm Q → E P Q → Conv P Q) :
    ∀ X f g, (Heavy X ∧ Dn X ∧ Ds f ∧ InLam X g ∧ Dn g) → ¬ HClash X f g Dm := by
  refine mode_driver (Done := fun X f g => Heavy X ∧ Ds f ∧ Ds g)
    (Qf := fun _ f _ A => lm A < lm f ∧ Ds A)
    (Qg := fun X _ g A => lm A < lm g ∧ (Ds A ∨ (InLam X A ∧ Dn A)))
    (fun h => h.1) (fun h => selAnd (selLam _ _) (selDs Sn.sP h.2.2.1))
    (fun h => selAnd (selLam _ _) (selLD Sn h.2.2.2.1 h.2.2.2.2)) (fun h => h.1) (fun h => h.1)
    ?_ ?_ ?_ ?_ (fun hP hQ hXP hXQ hR hE hne => reclash_path Sm hP hQ hXP hXQ hR hE hne)
  · intro X f g L L' hI hL _ hR hE hne
    exact hne (OHsm _ _ (Sn.sP.down (prec_le hL) hI.2.2.1) hR hE)
  · intro X f g V V' P P' Fv Fv' D D' hI k1 _ _ k4 _ _ _ k8 _
    have hs : StartE Ds Dn f X := start_of_small Sn.H hI.1 hI.2.1 hI.2.2.1
    have hi := hist_inv Sn.H hs (Sn.I hI.2.1) (Sn.I (Sn.H.sub hI.2.2.1)) k1
    rcases k8.2 with h | ⟨h1, h2⟩
    · exact Or.inr ⟨hi.2.2.2.2.1, k4.2, h⟩
    · exact Or.inl ⟨hi.2.2.2.2.1, hi.1, k4.2, lam_mono k1.le h1, h2⟩
  · intro X f g f' g' hI k1 k2
    have hf' : Ds f' := by
      rcases k1 with rfl | ⟨B, hp, -⟩
      · exact hI.2.2.1
      · exact Sn.sP.head' hp hI.2.2.1
    rcases k2 with rfl | ⟨B, hp, hun⟩
    · exact Or.inl ⟨hI.1, hI.2.1, hf', hI.2.2.2⟩
    · have hB : CLe B g := prec_le (prec_snd hp)
      rcases Sn.I hI.2.2.2.2 g' B (prec_le hp) hun with h | ⟨h1, h2, -⟩
      · exact Or.inr ⟨hI.1, hf', h⟩
      · exact Or.inl ⟨hI.1, hI.2.1, hf', lam_trans (lam_down hI.2.2.2.1 hB) h1, h2⟩
  · intro X f g hD
    exact not_hclash_mono (modeI Sn.sP OHss X f g hD) (fun _ _ => trivial)

theorem modeI_M {Ds : STerm → Prop} (sP : StageP Ds)
    (OH : ∀ P Q, Ds P → Ds Q → E P Q → Conv P Q) {X f g P Q : STerm} (hX : Heavy X) (hf : Ds f)
    (hg : Ds g) (hP : InM X f P) (hQ : InM X g Q) (hXP : CLt X P) (hXQ : CLt X Q) (hE : E P Q) :
    Conv P Q := by
  by_contra hne
  exact modeI sP OH X f g ⟨hX, hf, hg⟩ (reclash hP hQ hXP hXQ hE hne)

theorem barrier (Sn : SStage Ds Dn Φn) (Sm : SStage Dt Dm Φm)
    (OHss : ∀ P Q, Ds P → Ds Q → E P Q → Conv P Q) (OHsm : ∀ P Q, Ds P → Dm Q → E P Q → Conv P Q)
    {X f V Fv a b : STerm} (hs : StartE Ds Dn f X) (hh : Hist X f V Fv)
    (hp : Prec (.app (.app .s a) b) Fv) (hun : ¬ CLe a b) {P Q : STerm} (hP : CLe P (.app a V))
    (hQ : CLe Q (.app b V)) (hDQ : Dm Q) (hE : E P Q) : Conv P Q := by
  by_contra hne
  have hb : ¬ (CLe P V ∨ CLe Q V) := fun h =>
    hne (E_below hP hQ (clt_app _ _).le (clt_app _ _).le hE h)
  have lt : ∀ {M c : STerm}, CLe M (.app c V) → ¬ CLe M V → CLt V M := fun hM hn => by
    rcases CLe.total hM (clt_app _ V).le with h | h
    · exact (hn h).elim
    · exact CLt_of_CLe_not_conv h (fun e => hn ((CLe.refl _).conv_right e.symm))
  have hVP := lt hP (fun h => hb (Or.inl h))
  have hVQ := lt hQ (fun h => hb (Or.inr h))
  have hIX := Sn.I hs.2.1
  have hIf := Sn.I hs.2.2.1
  have hi := hist_inv Sn.H hs hIX hIf hh
  obtain ⟨-, h2⟩ := hist_unord Sn.H hs hIX hIf hh hp hun
  rcases hi.2.2.2.1 a b (prec_le hp) hun with ha | ⟨h1, -, -, h4⟩
  · rcases h2 with ⟨-, hbs⟩ | hbl
    · exact hne (modeI_M Sn.sP OHss hi.2.2.2.2.1 ha hbs (inM_nil hVP hP) (inM_nil hVQ hQ) hVP hVQ
        hE)
    · have hDb : Dn b := Sn.rP.down (prec_le (prec_snd hp)) hi.2.1
      exact modeII Sn Sm OHss OHsm V a b ⟨hi.2.2.2.2.1, hi.1, ha, hbl, hDb⟩
        (reclash_path Sm (inM_nil hVP hP) (inM_nil hVQ hQ) hVP hVQ hDQ hE hne)
  · exact lam_cold h4 h1 hun hVP hP hVQ hQ hE

end

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem tail_gen2 {X f : STerm} (hX : Heavy X) :
    ∀ {Z F : STerm}, Hist X f Z F → ∀ {A B : STerm}, Prec (.app (.app .s A) B) F → ¬ CLe A B →
      ¬ Conv Z X → ∃ (U : ℕ → STerm) (l : ℕ), USeq U l ∧ 2 ≤ l ∧ CLe (U 0) X ∧ CLt X (U 1) ∧
        Conv (U (l - 1)) Z ∧ Conv (U l) (.app B Z) ∧ Conv (U (l - 2)) B ∧
        (CLt (U 0) X → ∃ A2, CLe (.app (.app .s A2) (U 0)) X ∧ ¬ CLe A2 (U 0)) := by
  intro Z F hh
  induction hh with
  | nil => intro _ _ _ _ h; exact (h (.refl _)).elim
  | @step Z0 F0 A0 B0 h0 hp0 ih =>
    intro A B hp hun hZX
    have hXZ : CLt X (.app B0 Z0) := hist_lt (h0.step hp0) hZX
    rcases tail_step hX h0 hp0 hp hun with ⟨hBX, hBX'⟩ | ⟨hBZ, hXZ0, hun0⟩
    · let U : ℕ → STerm := fun i => match i with
        | 0 => B
        | 1 => .app B0 Z0
        | _ => .app B (.app B0 Z0)
      refine ⟨U, 2, ⟨fun j hj1 hjl => ?_, hBX.trans_lt hXZ⟩, le_rfl, hBX, hXZ, .refl _, .refl _,
        .refl _, fun h => ⟨A, hBX' h, hun⟩⟩
      obtain rfl : j = 1 := by omega
      exact .refl _
    · obtain ⟨U, l, hU, hl, h1, h2, h3, h4, -, h6⟩ :=
        ih hp0 hun0 (fun e => CLt.irrefl _ (hXZ0.trans_le ((CLe.refl _).conv_right e)))
      let U' : ℕ → STerm := fun i => if i = l + 1 then .app B (.app B0 Z0) else U i
      have hU' : ∀ i, i ≠ l + 1 → U' i = U i := fun i hi => by simp [U', hi]
      have hl1 : U' (l + 1) = .app B (.app B0 Z0) := by simp [U']
      refine ⟨U', l + 1, ⟨fun j hj1 hjl => ?_, ?_⟩, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hjl' : j < l
        · rw [hU' (j + 1) (by omega), hU' (j - 1) (by omega), hU' j (by omega)]
          exact hU.rc j hj1 hjl'
        · obtain rfl : j = l := by omega
          rw [hl1, hU' (j - 1) (by omega), hU' j (by omega)]
          exact conv_app (hBZ.trans h3.symm) h4.symm
      · rw [hU' 0 (by omega), hU' 1 (by omega)]; exact hU.first
      · rw [hU' 0 (by omega)]; exact h1
      · rw [hU' 1 (by omega)]; exact h2
      · rw [show l + 1 - 1 = l by omega, hU' l (by omega)]; exact h4
      · rw [hl1]; exact .refl _
      · rw [show l + 1 - 2 = l - 1 by omega, hU' (l - 1) (by omega)]; exact h3.trans hBZ.symm
      · rw [hU' 0 (by omega)]; exact h6

theorem hist_base_conv {Y g X : STerm} (hc : Conv Y X) :
    ∀ {Z F : STerm}, Hist Y g Z F → ∃ Z2 F2, Hist X g Z2 F2 ∧ Conv Z Z2 ∧ Conv F F2 := by
  intro Z F hh
  induction hh with
  | nil => exact ⟨X, g, .nil, hc, .refl _⟩
  | @step Z F A B _ hp ih =>
    obtain ⟨Z2, F2, h1, h2, h3⟩ := ih
    exact ⟨_, _, h1.step (prec_conv hp h3), conv_appR h2, conv_appR h2⟩

theorem inM_base_conv {Y g X T : STerm} (h : InM Y g T) (hc : Conv Y X) : InM X g T := by
  obtain ⟨Z, F, L, hh, hL, h1, h2⟩ := h
  obtain ⟨Z2, F2, k1, k2, k3⟩ := hist_base_conv hc hh
  exact ⟨Z2, F2, L, k1, prec_conv hL k3, h1.conv_left hc, h2.conv_right (conv_appR k2)⟩

theorem acnt_conv {Y X X' : STerm} (hc : Conv X X') : acnt Y X = acnt Y X' := by
  have k : ∀ {X X' : STerm}, Conv X X' → acnt Y X' ≤ acnt Y X := fun {X X'} hc => by
    obtain ⟨L, hl, hL⟩ := acnt_spec Y X
    exact hl ▸ acnt_min (fun z hz hz' => hL z hz (((CLe.refl _).conv_right hc).trans_lt hz'))
  exact le_antisymm (k hc.symm) (k hc)

theorem incone_down {W P Q : STerm} (h : InCone W P) (hQ : CLe Q P) : InCone W Q := by
  rcases h with h | ⟨d, c, z, h1, h2, h3⟩
  · exact Or.inl (hQ.trans h)
  · exact Or.inr ⟨d, c, z, h1, h2, hQ.trans h3⟩

section
variable {Ds Dn Dt Dm : STerm → Prop} {Φn Φm : STerm → STerm → Prop}

theorem mode3_final (Sn : SStage Ds Dn Φn) (Sm : SStage Dt Dm Φm)
    (OHsm : ∀ P Q, Ds P → Dm Q → E P Q → Conv P Q) (OHnt : ∀ P Q, Dn P → Dt Q → E P Q → Conv P Q)
    {a a' V V' L L' : STerm} (h1 : StartE Ds Dn a V) (h2 : StartE Dt Dm a' V') (hc : Conv V V')
    (k1 : CLe L (.app a V)) (k2 : CLe L' (.app a' V')) (hE : E L L') : Conv L L' := by
  by_contra hne
  have k2' : CLe L' (.app a' V) := k2.conv_right (conv_appR hc.symm)
  have hb : ¬ (CLe L V ∨ CLe L' V) := fun h =>
    hne (E_below k1 k2' (clt_app _ _).le (clt_app _ _).le hE h)
  have lt : ∀ {M c : STerm}, CLe M (.app c V) → ¬ CLe M V → CLt V M := fun hM hn => by
    rcases CLe.total hM (clt_app _ V).le with h | h
    · exact (hn h).elim
    · exact CLt_of_CLe_not_conv h (fun e => hn ((CLe.refl _).conv_right e.symm))
  have hVL := lt k1 (fun h => hb (Or.inl h))
  have hVL' := lt k2' (fun h => hb (Or.inr h))
  exact modeIII Sn Sm OHsm OHnt V a a' ⟨h1, startE_base Sm.rP h2 hc.symm⟩
    (reclash (inM_nil hVL k1) (inM_nil hVL' k2') hVL hVL' hE hne)

def DBClash (X f Y g : STerm) : Prop :=
  ∃ L L' Z F Z' F', Hist X f Z F ∧ Prec L F ∧ Hist Y g Z' F' ∧ Prec L' F' ∧ Conv Z Z' ∧
    E L L' ∧ ¬ Conv L L'

theorem dbclash_of_inM {X f Y g P Q : STerm} (hP : InM X f P) (hQ : InM Y g Q) (hXY : CLt X Y)
    (hYP : CLt Y P) (hYQ : CLt Y Q) (hE : E P Q) (hne : ¬ Conv P Q) : DBClash X f Y g := by
  obtain ⟨x1, p1, hx1, hp1, ha1, hA1⟩ := origin_path hP (hXY.trans_le hYP.le)
  obtain ⟨y1, p2, hy1, hp2, ha2, hA2⟩ := expose_above (orig_edgeP X f) ha1 hA1
    ((cle_of_conv hx1.symm).trans_lt hXY) (hYP.trans_le (cle_of_conv hp1))
  obtain ⟨x2, q1, hx2, hq1, hb2, hB2⟩ := origin_path hQ hYQ
  obtain ⟨L, L', W, W', h1, h2, h3, -, -, h6, h7, -⟩ :=
    clash_gen (orig_edgeP X f) (orig_edgeP Y g) ha2 hb2 hA2 hB2 (hy1.trans hx2.symm)
      (hp2.trans hp1) hq1 hE hne
  obtain ⟨Z, F, k1, k2, k3⟩ := h6
  obtain ⟨Z', F', k4, k5, k6⟩ := h7
  exact ⟨L, L', Z, F, Z', F', k1, k2, k4, k5, k3.trans (h3.trans k6.symm), h1, h2⟩

theorem lt_of_le_comp {M V T : STerm} (hM : CLe M T) (hV : CLe V T) (hn : ¬ CLe M V) : CLt V M := by
  rcases CLe.total hM hV with h | h
  · exact (hn h).elim
  · exact CLt_of_CLe_not_conv h (fun e => hn ((CLe.refl _).conv_right e.symm))

end

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem le_of_not_lt' {A B T : STerm} (hA : CLe A T) (hB : CLe B T) (h : ¬ CLt B A) : CLe A B := by
  rcases CLe.total hA hB with h' | h'
  · exact h'
  · by_cases hc : Conv B A
    · exact (CLe.refl A).conv_right hc.symm
    · exact (h (CLt_of_CLe_not_conv h' hc)).elim

theorem bracket {U : ℕ → STerm} {Y T : STerm} (h0 : CLe (U 0) Y) (hY : CLe Y T) :
    ∀ n, (∀ i, i ≤ n + 1 → CLe (U i) T) → CLt Y (U (n + 1)) →
      ∃ j, j ≤ n ∧ CLe (U j) Y ∧ CLt Y (U (j + 1))
  | 0, _, h => ⟨0, le_rfl, h0, h⟩
  | n + 1, hT, h => by
    by_cases h' : CLt Y (U (n + 1))
    · obtain ⟨j, hj, h1, h2⟩ := bracket h0 hY n (fun i hi => hT i (by omega)) h'
      exact ⟨j, by omega, h1, h2⟩
    · exact ⟨n + 1, le_rfl, le_of_not_lt' (hT _ (by omega)) hY h', h⟩

noncomputable def dbMeas (q : STerm × STerm × STerm × STerm) :=
  toLex (lm q.2.2.2, toLex (acnt q.2.2.1 q.1, lm q.2.1))

section
variable {Ds Dn Dt Dm : STerm → Prop} {Φn Φm : STerm → STerm → Prop}

theorem diffbase (Sn : SStage Ds Dn Φn) (Sm : SStage Dt Dm Φm)
    (OHss : ∀ P Q, Ds P → Ds Q → E P Q → Conv P Q) (OHtt : ∀ P Q, Dt P → Dt Q → E P Q → Conv P Q)
    (OHsm : ∀ P Q, Ds P → Dm Q → E P Q → Conv P Q) (OHnt : ∀ P Q, Dn P → Dt Q → E P Q → Conv P Q) :
    ∀ X f Y g, StartE Ds Dn f X → StartE Dt Dm g Y → CLt X Y → ¬ DBClash X f Y g := by
  have OHtn : ∀ P Q, Dt P → Dn Q → E P Q → Conv P Q :=
    fun P Q h1 h2 hE => (OHnt Q P h2 h1 hE.symm').symm
  suffices H : ∀ q : STerm × STerm × STerm × STerm, StartE Ds Dn q.2.1 q.1 →
      StartE Dt Dm q.2.2.2 q.2.2.1 → CLt q.1 q.2.2.1 → ¬ DBClash q.1 q.2.1 q.2.2.1 q.2.2.2 from
    fun X f Y g => H (X, f, Y, g)
  intro q
  refine WellFounded.induction (C := fun q : STerm × STerm × STerm × STerm =>
      StartE Ds Dn q.2.1 q.1 → StartE Dt Dm q.2.2.2 q.2.2.1 → CLt q.1 q.2.2.1 →
        ¬ DBClash q.1 q.2.1 q.2.2.1 q.2.2.2)
    (InvImage.wf dbMeas wellFounded_lt) q ?_
  rintro ⟨X, f, Y, g⟩ ih hs hg hXY ⟨L, L', Z, F, Z', F', h1, hL, h2, hL', hZZ, hE, hne⟩
  simp only at hs hg hXY
  have hiF := hist_inv Sn.H hs (Sn.I hs.2.1) (Sn.I hs.2.2.1) h1
  have hiG := hist_inv Sm.H hg (Sm.I hg.2.1) (Sm.I hg.2.2.1) h2
  have hLD : Dn L := Sn.rP.down (prec_le hL) hiF.2.1
  have hL'D : Dm L' := Sm.rP.down (prec_le hL') hiG.2.1
  have hYZ : CLe Y Z := h2.le.conv_right hZZ.symm
  have hXZ : CLt X Z := hXY.trans_le hYZ
  rcases h1.cases' with ⟨rfl, -⟩ | ⟨Zp, Fp, A0, B0, hp, hpp, rfl, rfl⟩
  · exact CLt.irrefl _ hXZ
  have k1 : CLe L (.app A0 Zp) := prec_le hL
  have F1 : ∀ P' Q', CLe P' L → CLe Q' (.app B0 Zp) → Dm Q' → E P' Q' → Conv P' Q' := by
    intro P' Q' hP' hQ' hD hE'
    by_cases u0 : CLe A0 B0
    · exact cone (incone_down (origin_last hp hpp u0 hL).1 hP') (Or.inl hQ') hE'
    · exact barrier Sn Sm OHss OHsm hs hp hpp u0 (hP'.trans k1) hQ' hD hE'
  by_cases hZY : Conv Z' Y
  · obtain ⟨rfl, rfl⟩ := hist_conv_base h2 hZY
    rcases hg.2.2.2 with gs | ⟨gl, -⟩
    · exact hne (OHnt _ _ hLD (Sm.sP.down (prec_le hL') gs) hE)
    have hL'l : InLam (.app B0 Zp) L' := lam_mono hYZ (lam_down gl (prec_le hL'))
    have kX : CLe X (.app A0 Zp) := hp.le.trans (clt_app _ _).le
    rcases CLe.total k1 kX with hLX | hXL
    · exact hne (cone (Or.inl (hLX.trans hXZ.le)) (lam_cone hL'l) hE)
    · obtain ⟨X', hX'L', hEX⟩ := cut_transfer hE hXL
      have hXX' : Conv X X' := cone (Or.inl hXZ.le) (lam_cone (lam_down hL'l hX'L')) hEX
      have hXL' : CLe X L' := hX'L'.conv_left hXX'.symm
      have hL'Z : CLe L' (.app B0 Zp) := by
        by_contra h
        exact hs.1 (lam_heavy hL'l h hXL' hXZ.le)
      exact hne (F1 L L' (CLe.refl _) hL'Z hL'D hE)
  rcases h2.cases' with ⟨rfl, -⟩ | ⟨Zq, Fq, A1, B1, hq, hqq, rfl, rfl⟩
  · exact hZY (.refl _)
  have k2 : CLe L' (.app A1 Zq) := prec_le hL'
  have G1 : ∀ P' Q', CLe P' L' → CLe Q' (.app B1 Zq) → Dn Q' → E P' Q' → Conv P' Q' := by
    intro P' Q' hP' hQ' hD hE'
    by_cases u1 : CLe A1 B1
    · exact cone (incone_down (origin_last hq hqq u1 hL').1 hP') (Or.inl hQ') hE'
    · exact barrier Sm Sn OHtt OHtn hg hq hqq u1 (hP'.trans k2) hQ' hD hE'
  have nL : ¬ CLe L (.app B0 Zp) := fun h =>
    hne (G1 L' L (CLe.refl _) (h.conv_right hZZ) hLD hE.symm').symm
  have nL' : ¬ CLe L' (.app B0 Zp) := fun h => hne (F1 L L' (CLe.refl _) h hL'D hE)
  have hZqZ : CLe Zq (.app B0 Zp) := (clt_app B1 Zq).le.conv_right hZZ.symm

  have key : ∀ f' X' g' Y', StartE Ds Dn f' X' → StartE Dt Dm g' Y' → CLe X' Y → CLe Y Y' →
      CLe Y' (.app B0 Zp) → CLt X' L → CLt Y' L' → InM X' f' L → InM Y' g' L' → Dm Y' →
      (CLt X' Y' → dbMeas (X', f', Y', g') < dbMeas (X, f, Y, g)) → False := by
    intro f' X' g' Y' hf' hg' hX'Y hYY' hY'Z hX'L hY'L' hIf hIg hY'D hmeas
    obtain ⟨Y'', hY''L, hEY⟩ := cut_transfer hE.symm' hY'L'.le
    have hc : Conv Y'' Y' := F1 Y'' Y' hY''L hY'Z hY'D hEY.symm'
    have hY'L : CLe Y' L := hY''L.conv_left hc
    have hY'Lt : CLt Y' L := CLt_of_CLe_not_conv hY'L (fun e =>
      nL (((CLe.refl L).conv_right e.symm).trans hY'Z))
    by_cases hXY' : Conv X' Y'
    · have hX'L' : CLt X' L' := ((CLe.refl X').conv_right hXY').trans_lt hY'L'
      exact modeIII Sn Sm OHsm OHnt X' f' g' ⟨hf', startE_base Sm.rP hg' hXY'.symm⟩
        (reclash hIf (inM_base_conv hIg hXY'.symm) hX'L hX'L' hE hne)
    · have hlt : CLt X' Y' := CLt_of_CLe_not_conv (hX'Y.trans hYY') hXY'
      exact ih (X', f', Y', g') (hmeas hlt) hf' hg' hlt
        (dbclash_of_inM hIf hIg hlt hY'Lt hY'L' hE hne)

  have fside : (CLe A0 B0 ∨ ¬ CLt Y Zp) → ∃ f' X', StartE Ds Dn f' X' ∧ CLe X' Y ∧ CLt X' L ∧
      InM X' f' L ∧ ((f' = f ∧ X' = X ∧ CLe A0 B0) ∨ (¬ CLe A0 B0 ∧ f' = A0 ∧ X' = Zp)) := by
    intro hcase
    by_cases u0 : CLe A0 B0
    · have hXL : CLt X L := lt_of_le_comp k1 (hp.le.trans (clt_app _ _).le)
        (fun h => nL (h.trans (hXY.le.trans hYZ)))
      exact ⟨f, X, hs, hXY.le, hXL, (origin_last hp hpp u0 hL).2 hXL.le, Or.inl ⟨rfl, rfl, u0⟩⟩
    · have hZpY : CLe Zp Y := le_of_not_lt' (clt_app _ _).le hYZ (hcase.resolve_left u0)
      have hZL : CLt Zp L := lt_of_le_comp k1 (clt_app _ _).le
        (fun h => nL (h.trans (hZpY.trans hYZ)))
      exact ⟨A0, Zp, (hist_unord Sn.H hs (Sn.I hs.2.1) (Sn.I hs.2.2.1) hp hpp u0).1, hZpY, hZL,
        inM_nil hZL k1, Or.inr ⟨u0, rfl, rfl⟩⟩

  have gside : ∀ g' Y', StartE Dt Dm g' Y' → CLe Y Y' → CLe Y' Zq ∨ Y' = Y → CLe Y' (.app A1 Zq) →
      Dm Y' → (CLe L' (.app g' Y') ∨ (g' = g ∧ Y' = Y ∧ CLe A1 B1)) →
      ∃ hY'Z : CLe Y' (.app B0 Zp), CLt Y' L' ∧ InM Y' g' L' := by
    intro g' Y' hg' hYY' hY'q hY'A hY'D hL'g
    have hY'Z : CLe Y' (.app B0 Zp) := by
      rcases hY'q with h | rfl
      · exact h.trans hZqZ
      · exact hYZ
    have hY'L' : CLt Y' L' := lt_of_le_comp k2 hY'A (fun h => nL' (h.trans hY'Z))
    refine ⟨hY'Z, hY'L', ?_⟩
    rcases hL'g with h | ⟨rfl, rfl, u1⟩
    · exact inM_nil hY'L' h
    · exact (origin_last hq hqq u1 hL').2 hY'L'.le
  have meas_f : ∀ f' X', ((f' = f ∧ X' = X ∧ CLe A0 B0) ∨ (¬ CLe A0 B0 ∧ f' = A0 ∧ X' = Zp)) →
      ¬ CLe A0 B0 → CLt X' Y → dbMeas (X', f', Y, g) < dbMeas (X, f, Y, g) := by
    intro f' X' hf u0 hlt
    rcases hf with ⟨-, -, h⟩ | ⟨-, hf1, hX1⟩
    · exact (u0 h).elim
    subst f' X'
    unfold dbMeas
    rw [Prod.Lex.toLex_lt_toLex]
    refine Or.inr ⟨rfl, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]
    by_cases hXZp : CLt X Zp
    · exact Or.inl (acnt_lt ⟨hlt, B0, hYZ⟩ hXZp)
    · have hc : Conv Zp X := by
        by_contra hn
        exact hXZp (CLt_of_CLe_not_conv hp.le (fun e => hn e.symm))
      obtain ⟨-, rfl⟩ := hist_conv_base hp hc
      exact Or.inr ⟨acnt_conv hc, lm_unord hpp u0⟩
  have meas_g : ∀ f' X' g' Y', lm g' < lm g →
      dbMeas (X', f', Y', g') < dbMeas (X, f, Y, g) := by
    intro f' X' g' Y' h
    unfold dbMeas
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inl h

  by_cases u01 : CLe A0 B0 ∧ CLe A1 B1
  · exact hne (cone (origin_last hp hpp u01.1 hL).1
      (incone_conv (origin_last hq hqq u01.2 hL').1 hZZ.symm) hE)
  by_cases c1 : ¬ CLe A0 B0 ∧ CLt Y Zp
  ·
    obtain ⟨U, l, hU, hl, h0, -, h3, h4, h5, -⟩ := tail_gen2 hs.1 hp hpp c1.1
      (fun e => CLt.irrefl _ ((hXY.trans_le c1.2.le).trans_le ((CLe.refl _).conv_right e)))
    have hw : CLt Y (U (l - 2 + 1)) := by
      rw [show l - 2 + 1 = l - 1 by omega]
      exact c1.2.trans_le ((CLe.refl _).conv_right h3.symm)
    obtain ⟨j, hjl, hjY, hYj⟩ := bracket (h0.trans hXY.le) hYZ (l - 2)
      (fun i hi => (hU.le (show i ≤ l by omega) le_rfl).conv_right h4) hw
    let U' : ℕ → STerm := fun i => U (j + i)
    have hU' : USeq U' (l - j) := ⟨fun i hi1 hil => by
        show Conv (U (j + (i + 1))) (.app (U (j + (i - 1))) (U (j + i)))
        rw [show j + (i + 1) = j + i + 1 by omega, show j + (i - 1) = j + i - 1 by omega]
        exact hU.rc (j + i) (by omega) (by omega),
      by show CLt (U (j + 0)) (U (j + 1)); simpa using hU.step (j := j) (by omega)⟩
    obtain ⟨P', Zv, Fv, D', hv1, hv2, hv3, hv4, hv5, hv6, -⟩ :=
      sync_Q (Q := fun _ => True) hU' (by omega) (show CLe (U (j + 0)) Y by simpa using hjY)
        (show CLt Y (U (j + 1)) from hYj) (hq.step hqq)
        (show Conv (.app B1 Zq) (U (j + (l - j))) by
          rw [show j + (l - j) = l by omega]; exact hZZ.symm.trans h4.symm)
        (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    injection hv5 with e1 e2
    subst e1 e2
    injection hv6 with e3 _
    subst e3
    have hv2' : Conv Zq (U (l - 1)) := by
      have := hv2; simp only [U'] at this; rwa [show j + (l - j - 1) = l - 1 by omega] at this
    have hv4' : Conv B1 (U (l - 2)) := by
      have := hv4; simp only [U'] at this; rwa [show j + (l - j - 2) = l - 2 by omega] at this
    have hDV : CLe B1 Zq :=
      ((hU.le (show l - 2 ≤ l - 1 by omega) (by omega)).conv_left hv4'.symm).conv_right hv2'.symm
    exact hne (mode3_final Sn Sm OHsm OHnt
      (hist_unord Sn.H hs (Sn.I hs.2.1) (Sn.I hs.2.2.1) hp hpp c1.1).1
      (hist_end_SE Sm hg hv1 hv3 hDV) (h3.symm.trans hv2'.symm) k1 k2 hE)
  have hcase : CLe A0 B0 ∨ ¬ CLt Y Zp := by
    by_cases u0 : CLe A0 B0
    · exact Or.inl u0
    · exact Or.inr (fun h => c1 ⟨u0, h⟩)
  obtain ⟨f', X', hf', hX'Y, hX'L, hIf, hfc⟩ := fside hcase
  have hgZq : Dm Zq := (hist_inv Sm.H hg (Sm.I hg.2.1) (Sm.I hg.2.2.1) hq).1
  have hg1 : ¬ CLe A1 B1 → StartE Dt Dm A1 Zq := fun u1 =>
    (hist_unord Sm.H hg (Sm.I hg.2.1) (Sm.I hg.2.2.1) hq hqq u1).1
  by_cases c2 : ¬ CLe A1 B1 ∧ ¬ Conv Zq Y
  · obtain ⟨U, l, hU, hl, h0, h1', h3, h4, h5, h6⟩ := tail_gen2 hg.1 hq hqq c2.1 c2.2
    have hZl : Conv (.app B0 Zp) (U l) := hZZ.trans h4.symm
    by_cases hU0 : Conv (U 0) Y
    · obtain ⟨P', Zv, Fv, D', -, -, -, -, hv5, hv6, hv7⟩ :=
        sync_Q (Q := fun A => lm A < lm g) hU hl h0 h1' (hq.step hqq) h4.symm (selLam Y g).1
          (fun Z F A D hs' hp' hD => (selLam Y g).2 Z F A hs'.1
            (fun e => CLt.irrefl _ (h1'.trans_le ((CLe.refl _).conv_right (hs'.2.1.symm.trans e))))
            ((prec_le hp').conv_left (conv_appR (hD.trans hU0))))
      injection hv6 with e1 _
      subst e1
      obtain ⟨hY'Z, hY'L', hIg⟩ := gside A1 Zq (hg1 c2.1) hq.le (Or.inl (CLe.refl _))
        (clt_app _ _).le hgZq (Or.inl k2)
      exact key f' X' A1 Zq hf' (hg1 c2.1) hX'Y hq.le hY'Z hX'L hY'L' hIf hIg hgZq
        (fun _ => meas_g f' X' A1 Zq hv7)
    · obtain ⟨A2, hA2, hA2u⟩ := h6 (CLt_of_CLe_not_conv h0 hU0)
      have hU0X : CLe (U 0) X := by
        refine le_of_not_lt' h0 hXY.le (fun hlt => hA2u ?_)
        exact (origin_ord hs.1 (hp.step hpp) (Prec.refl' (.refl _))
          (hA2.trans (hYZ.trans (clt_app _ _).le)) hlt).le
      obtain ⟨P, Zv, Fv, D, hv1, hv2, hv3, hv4, hv5, hv6, -⟩ :=
        sync_Q (Q := fun _ => True) hU hl hU0X (hXY.trans_le h1'.le) (hp.step hpp) hZl
          (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
      injection hv5 with e1 e2
      subst e1 e2
      injection hv6 with e3 _
      subst e3
      have hDV : CLe B0 Zp :=
        ((hU.le (show l - 2 ≤ l - 1 by omega) (by omega)).conv_left hv4.symm).conv_right hv2.symm
      exact hne (mode3_final Sn Sm OHsm OHnt (hist_end_SE Sn hs hv1 hv3 hDV) (hg1 c2.1)
        (hv2.trans h3) k1 k2 hE)
  · by_cases u1 : CLe A1 B1
    · obtain ⟨hY'Z, hY'L', hIg⟩ := gside g Y hg (CLe.refl _) (Or.inr rfl)
        (hq.le.trans (clt_app _ _).le) hg.2.1 (Or.inr ⟨rfl, rfl, u1⟩)
      exact key f' X' g Y hf' hg hX'Y (CLe.refl _) hY'Z hX'L hY'L' hIf hIg hg.2.1
        (fun hlt => meas_f f' X' hfc (fun h => u01 ⟨h, u1⟩) hlt)
    · have hZqY : Conv Zq Y := by by_contra h; exact c2 ⟨u1, h⟩
      obtain ⟨-, rfl⟩ := hist_conv_base hq hZqY
      obtain ⟨hY'Z, hY'L', hIg⟩ := gside A1 Zq (hg1 u1) hq.le (Or.inl (CLe.refl _))
        (clt_app _ _).le hgZq (Or.inl k2)
      exact key f' X' A1 Zq hf' (hg1 u1) hX'Y hq.le hY'Z hX'L hY'L' hIf hIg hgZq
        (fun _ => meas_g f' X' A1 Zq (lm_unord hqq u1))

end

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

namespace Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

open Boundless.Problems.Curated.SCombinatorWordProblem Relation

theorem E_S {P Q : STerm} (hE : E P Q) (hP : Conv P .s) : Conv P Q := by
  have e := conv_s_iff.1 hP
  subst e
  have := heval_to_s (BT_s (E_adm.bt hE) .s)
  subst this
  exact .refl _

section
variable {Ds Dn Dt Dm : STerm → Prop} {Φn Φm : STerm → STerm → Prop}

theorem succ_step (Sn : SStage Ds Dn Φn) (Sm : SStage Dt Dm Φm)
    (OHss : ∀ P Q, Ds P → Ds Q → E P Q → Conv P Q) (OHtt : ∀ P Q, Dt P → Dt Q → E P Q → Conv P Q)
    (OHsm : ∀ P Q, Ds P → Dm Q → E P Q → Conv P Q) (OHnt : ∀ P Q, Dn P → Dt Q → E P Q → Conv P Q) :
    ∀ P Q, Dn P → Dm Q → E P Q → Conv P Q := by
  intro P Q hP hQ hE
  by_contra hne
  have OHtn : ∀ P Q, Dt P → Dn Q → E P Q → Conv P Q :=
    fun P Q h1 h2 hE => (OHnt Q P h2 h1 hE.symm').symm
  have OHms : ∀ P Q, Dm P → Ds Q → E P Q → Conv P Q :=
    fun P Q h1 h2 hE => (OHsm Q P h2 h1 hE.symm').symm
  obtain ⟨p', hp', hAp⟩ := Sn.path hP
  obtain ⟨q', hq', hAq⟩ := Sm.path hQ
  have hpS : p' ≠ .s := by
    rintro rfl
    exact hne (E_S hE hp')
  have hqS : q' ≠ .s := by
    rintro rfl
    exact hne (E_S hE.symm' hq').symm
  obtain ⟨L, L', W, W', h1, h2, h3, -, -, h6, h7, -⟩ :=
    clash_gen Sn.eP Sm.eP (above_s hpS) (above_s hqS) hAp hAq (.refl _) hp'.symm hq'.symm hE hne
  rcases Sn.read h6 with hs | ⟨f, X, hsf, hof⟩
  · exact h2 (OHsm _ _ hs (Sm.coef h7) h1)
  rcases Sm.read h7 with ht | ⟨g, Y, hsg, hog⟩
  · exact h2 (OHnt _ _ (Sn.coef h6) ht h1)
  obtain ⟨Z, F, k1, k2, k3⟩ := hof
  obtain ⟨Z', F', k4, k5, k6⟩ := hog
  have hZZ : Conv Z Z' := k3.trans (h3.trans k6.symm)
  have hXZ : CLe X Z := k1.le
  have hYZ : CLe Y Z := k4.le.conv_right hZZ.symm
  rcases CLe.total hXZ hYZ with hXY | hYX
  · by_cases hc : Conv X Y
    · obtain ⟨Z2, F2, k7, k8, k9⟩ := hist_base_conv hc.symm k4
      exact modeIII Sn Sm OHsm OHnt X f g ⟨hsf, startE_base Sm.rP hsg hc.symm⟩
        ⟨L, L', Z, F, Z2, F2, k1, k2, k7, prec_conv k5 k9, hZZ.trans k8, trivial, h1, h2⟩
    · exact diffbase Sn Sm OHss OHtt OHsm OHnt X f Y g hsf hsg (CLt_of_CLe_not_conv hXY hc)
        ⟨L, L', Z, F, Z', F', k1, k2, k4, k5, hZZ, h1, h2⟩
  · by_cases hc : Conv Y X
    · obtain ⟨Z2, F2, k7, k8, k9⟩ := hist_base_conv hc k4
      exact modeIII Sn Sm OHsm OHnt X f g ⟨hsf, startE_base Sm.rP hsg hc⟩
        ⟨L, L', Z, F, Z2, F2, k1, k2, k7, prec_conv k5 k9, hZZ.trans k8, trivial, h1, h2⟩
    · exact diffbase Sm Sn OHtt OHss OHtn OHms Y g X f hsg hsf (CLt_of_CLe_not_conv hYX hc)
        ⟨L', L, Z', F', Z, F, k4, k5, k1, k2, hZZ.symm, h1.symm', fun h => h2 h.symm⟩

end

def Stg : ℕ × ℕ → STerm → Prop
  | (0, n) => D0 n
  | (_ + 1, n) => D1 B1 B2 n

def Φstg : ℕ × ℕ → STerm → STerm → Prop
  | (0, n) => Φ0 n
  | (_ + 1, n) => Φ1 B1 B2 n

theorem sstage_D0 (n : ℕ) : SStage (D0 n) (D0 (n + 1)) (Φ0 (n + 1)) where
  H := filtHyp (stageP_D0 n)
  sP := stageP_D0 n
  rP := stageP_D0 (n + 1)
  I := fun h => iun_DSucc (stageP_D0 n) extras_NoB h
  eP := edgeP_Φ0 (n + 1)
  read := fun h => edgeR_read (fun h' => coef_D0 n h') h
  coef := fun h => coef_D0 (n + 1) h
  path := fun h => path_D0 (n + 1) h

theorem sstage_D1 : ∀ n, SStage (D1 B1 B2 n) (D1 B1 B2 (n + 1)) (Φ1 B1 B2 (n + 1))
  | 0 => {
      H := filtHyp stageP_Dω
      sP := stageP_Dω
      rP := stageP_D1 extrasOK 1
      I := fun h => iun_DSucc stageP_Dω extrasOK.e1 h
      eP := edgeP_Φ1 extrasOK 1
      read := fun h => edgeR_read (fun h' => coef_Dω h') h
      coef := fun h => coef_D1 extrasOK 1 h
      path := fun h => path_D1 extrasOK 1 h }
  | 1 => {
      H := filtHyp (stageP_D1 extrasOK 1)
      sP := stageP_D1 extrasOK 1
      rP := stageP_D1 extrasOK 2
      I := fun h => iun_DSucc (stageP_D1 extrasOK 1) extrasOK.e2 h
      eP := edgeP_Φ1 extrasOK 2
      read := fun h => edgeR_read (fun h' => coef_D1 extrasOK 1 h') h
      coef := fun h => coef_D1 extrasOK 2 h
      path := fun h => path_D1 extrasOK 2 h }
  | n + 2 => {
      H := filtHyp (stageP_D1 extrasOK (n + 2))
      sP := stageP_D1 extrasOK (n + 2)
      rP := stageP_D1 extrasOK (n + 3)
      I := fun h => iun_DSucc (stageP_D1 extrasOK (n + 2)) extras_NoB h
      eP := edgeP_Φ1 extrasOK (n + 3)
      read := fun h => edgeR_read (fun h' => coef_D1 extrasOK (n + 2) h') h
      coef := fun h => coef_D1 extrasOK (n + 3) h
      path := fun h => path_D1 extrasOK (n + 3) h }

theorem sstage : ∀ (i n : ℕ), SStage (Stg (i, n)) (Stg (i, n + 1)) (Φstg (i, n + 1))
  | 0, n => sstage_D0 n
  | _ + 1, n => sstage_D1 n

def CCst (a b : ℕ × ℕ) : Prop := ∀ P Q, Stg a P → Stg b Q → E P Q → Conv P Q

noncomputable def keyP (p : (ℕ × ℕ) × (ℕ × ℕ)) : Lex (Lex (ℕ × ℕ) × Lex (ℕ × ℕ)) :=
  toLex (max (toLex p.1) (toLex p.2), min (toLex p.1) (toLex p.2))

theorem keyP_symm (a b : ℕ × ℕ) : keyP (a, b) = keyP (b, a) := by
  unfold keyP
  rw [max_comm, min_comm]

theorem key_lt_left {a a' b : ℕ × ℕ} (h : toLex a' < toLex a) : keyP (a', b) < keyP (a, b) := by
  unfold keyP
  rw [Prod.Lex.toLex_lt_toLex]
  rcases lt_trichotomy (toLex a) (toLex b) with hab | hab | hab
  · rw [max_eq_right hab.le, max_eq_right (h.trans hab).le, min_eq_left hab.le,
      min_eq_left (h.trans hab).le]
    exact Or.inr ⟨rfl, h⟩
  · rw [← hab, max_self, min_self, max_eq_right h.le, min_eq_left h.le]
    exact Or.inr ⟨rfl, h⟩
  · rw [max_eq_left hab.le]
    exact Or.inl (max_lt h hab)

theorem key_lt_right {a b b' : ℕ × ℕ} (h : toLex b' < toLex b) : keyP (a, b') < keyP (a, b) := by
  rw [keyP_symm a b', keyP_symm a b]
  exact key_lt_left h

theorem key_lt_diag {a b c : ℕ × ℕ} (h : toLex c < toLex a) : keyP (c, c) < keyP (a, b) := by
  unfold keyP
  rw [Prod.Lex.toLex_lt_toLex]
  rw [max_self]
  exact Or.inl (h.trans_le (le_max_left _ _))

theorem key_lt_diag' {a b c : ℕ × ℕ} (h : toLex c < toLex b) : keyP (c, c) < keyP (a, b) := by
  rw [keyP_symm a b]
  exact key_lt_diag h

theorem lex_pred (i n : ℕ) : toLex (i, n) < toLex (i, n + 1) :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, by omega⟩)

theorem lex_0_succ (k i : ℕ) : toLex (0, k) < toLex (i + 1, 0) :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl (by omega))

theorem E_conv_all : ∀ p : (ℕ × ℕ) × (ℕ × ℕ), CCst p.1 p.2 := by
  intro p
  refine WellFounded.induction (C := fun p : (ℕ × ℕ) × (ℕ × ℕ) => CCst p.1 p.2)
    (InvImage.wf keyP wellFounded_lt) p ?_
  rintro ⟨⟨i, n⟩, ⟨j, m⟩⟩ ih P Q hP hQ hE
  match i, n, j, m, hP, hQ with
  | 0, 0, _, _, hP, _ => exact E_S hE hP
  | _, _, 0, 0, _, hQ => exact (E_S hE.symm' hQ).symm
  | i + 1, 0, j, m, hP, hQ =>
    obtain ⟨k, hk⟩ := hP
    exact ih ((0, k), (j, m)) (key_lt_left (lex_0_succ k i)) P Q hk hQ hE
  | i, n, j + 1, 0, hP, hQ =>
    obtain ⟨k, hk⟩ := hQ
    exact ih ((i, n), (0, k)) (key_lt_right (lex_0_succ k j)) P Q hP hk hE
  | i, n + 1, j, m + 1, hP, hQ =>
    exact succ_step (sstage i n) (sstage j m)
      (ih ((i, n), (i, n)) (key_lt_diag (lex_pred i n)))
      (ih ((j, m), (j, m)) (key_lt_diag' (lex_pred j m)))
      (ih ((i, n), (j, m + 1)) (key_lt_left (lex_pred i n)))
      (ih ((i, n + 1), (j, m)) (key_lt_right (lex_pred j m))) P Q hP hQ hE

theorem hcore : ∀ a b, E a b → Conv a b := fun a b hE => by
  obtain ⟨n, hn⟩ := coverage a
  obtain ⟨m, hm⟩ := coverage b
  exact E_conv_all ((1, n), (1, m)) a b hn hm hE

theorem goal : Goal := goal_of_C hcore

end Boundless.Problems.Curated.SCombinatorWordProblem.Scratch

theorem BR.solution : Boundless.Problems.Curated.SCombinatorWordProblem.Goal :=
  Boundless.Problems.Curated.SCombinatorWordProblem.Scratch.goal
