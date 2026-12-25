import Boundless.Problems.Curated.CubicDiameterFive
import Mathlib.Data.Finset.Card

namespace CubicDiameterFiveProof

private def baseNbr (b : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  match b with
  | 0 => (1, 6, 5, 0, 5, 2)
  | 1 => (0, 1, 7, 2, 8, 0)
  | 2 => (3, 3, 4, 2, 4, 6)
  | 3 => (2, 4, 5, 1, 8, 6)
  | 4 => (2, 1, 2, 5, 6, 1)
  | 5 => (0, 0, 0, 5, 3, 6)
  | 6 => (4, 6, 8, 4, 9, 2)
  | 7 => (1, 5, 9, 0, 9, 6)
  | 8 => (1, 0, 3, 1, 6, 3)
  | _ => (6, 5, 7, 0, 7, 1)

private def liftVert (d g s : Nat) : Nat :=
  d * 7 + (g + s) % 7

private def nbrNat (v k : Nat) : Nat :=
  let b := v / 7
  let g := v % 7
  let t := baseNbr b
  match k with
  | 0 => liftVert t.1 g t.2.1
  | 1 => liftVert t.2.2.1 g t.2.2.2.1
  | _ => liftVert t.2.2.2.2.1 g t.2.2.2.2.2

private theorem nbrNat_lt (v : Fin 70) (k : Fin 3) : nbrNat v.val k.val < 70 := by
  revert v k
  decide

private def nbr (v : Fin 70) (k : Fin 3) : Fin 70 :=
  ⟨nbrNat v.val k.val, nbrNat_lt v k⟩

private def adjBool (u v : Fin 70) : Bool :=
  (nbr u 0 == v) || (nbr u 1 == v) || (nbr u 2 == v)

private theorem adjBool_irrefl : ∀ v : Fin 70, adjBool v v = false := by
  decide

private theorem nbr_symm_check :
    ∀ v : Fin 70, adjBool (nbr v 0) v = true ∧ adjBool (nbr v 1) v = true ∧ adjBool (nbr v 2) v = true := by
  decide

private theorem adjBool_symm : ∀ u v : Fin 70, adjBool u v = true → adjBool v u = true := by
  intro u v huv
  have hcheck := nbr_symm_check u
  unfold adjBool at huv
  simp only [Bool.or_eq_true, beq_iff_eq] at huv
  rcases huv with (h0 | h1) | h2
  · subst h0; exact hcheck.1
  · subst h1; exact hcheck.2.1
  · subst h2; exact hcheck.2.2

private def G70 : SimpleGraph (Fin 70) where
  Adj u v := adjBool u v = true
  symm := ⟨fun u v h => adjBool_symm u v h⟩
  loopless := ⟨fun v hv => by rw [adjBool_irrefl v] at hv; exact Bool.noConfusion hv⟩

private theorem G70_adj_nbr (v : Fin 70) (k : Fin 3) : G70.Adj v (nbr v k) := by
  change adjBool v (nbr v k) = true
  unfold adjBool
  match k with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp
  | ⟨2, _⟩ => simp

private theorem G70_deg_le_three (v : Fin 70) : {w | G70.Adj v w}.ncard ≤ 3 := by
  have hsub : {w | G70.Adj v w} ⊆ ({nbr v 0, nbr v 1, nbr v 2} : Set (Fin 70)) := by
    intro w hw
    change adjBool v w = true at hw
    unfold adjBool at hw
    simp only [Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with (h0 | h1) | h2
    · exact Or.inl h0.symm
    · exact Or.inr (Or.inl h1.symm)
    · exact Or.inr (Or.inr h2.symm)
  have hfin : ({nbr v 0, nbr v 1, nbr v 2} : Set (Fin 70)).Finite :=
    Set.toFinite _
  calc
    {w | G70.Adj v w}.ncard ≤ ({nbr v 0, nbr v 1, nbr v 2} : Set (Fin 70)).ncard :=
      Set.ncard_le_ncard hsub hfin
    _ ≤ 3 := by
      have h1 : ({nbr v 0, nbr v 1, nbr v 2} : Set (Fin 70)).ncard ≤
          ({nbr v 1, nbr v 2} : Set (Fin 70)).ncard + 1 :=
        Set.ncard_insert_le _ _
      have h2 : ({nbr v 1, nbr v 2} : Set (Fin 70)).ncard ≤
          ({nbr v 2} : Set (Fin 70)).ncard + 1 :=
        Set.ncard_insert_le _ _
      have h3 : ({nbr v 2} : Set (Fin 70)).ncard = 1 :=
        Set.ncard_singleton _
      omega

private def hopTable (b : Nat) : Nat :=
  match b with
  | 0 => 873000565948274526441566414345980591778199
  | 1 => 399686254398455897798922481450680276084306
  | 2 => 381145590397876619797551970798427290769698
  | 3 => 98536130318663527313478369837709229435476
  | 4 => 24534107792604019234192903496382485464210
  | 5 => 523189793886931524269308725514976603703705
  | 6 => 550782319014670463923892017187430980997761
  | 7 => 916466369219256022428582667089234878923268
  | 8 => 399697070034541181980338661935397710375250
  | _ => 905748798554334715762918348540705306722596

private def hopChoice (b : Fin 10) (v : Fin 70) : Nat :=
  (hopTable b.val >>> (2 * v.val)) &&& 3

private def rootOf (b : Fin 10) : Fin 70 :=
  ⟨b.val * 7, by omega⟩

private def stepVertex (b : Fin 10) (v : Fin 70) : Fin 70 :=
  match hopChoice b v with
  | 0 => nbr v 0
  | 1 => nbr v 1
  | 2 => nbr v 2
  | _ => v

private def reachIn (b : Fin 10) : Nat → Fin 70 → Bool
  | 0, v => v == rootOf b
  | n + 1, v =>
    if v == rootOf b then true
    else
      match hopChoice b v with
      | 0 => reachIn b n (nbr v 0)
      | 1 => reachIn b n (nbr v 1)
      | 2 => reachIn b n (nbr v 2)
      | _ => false

private theorem reach5_all : ∀ b : Fin 10, ∀ v : Fin 70, reachIn b 5 v = true := by
  decide

private theorem walk_from_reach (b : Fin 10) :
    ∀ (n : Nat) (v : Fin 70), reachIn b n v = true →
      ∃ p : G70.Walk v (rootOf b), p.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro v h
    simp only [reachIn, beq_iff_eq] at h
    subst h
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | succ n ih =>
    intro v h
    unfold reachIn at h
    by_cases hv : v == rootOf b
    · rw [beq_iff_eq] at hv
      subst hv
      exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      cases hc : hopChoice b v with
      | zero =>
        rw [hc] at h
        obtain ⟨p, hp⟩ := ih (nbr v 0) h
        exact ⟨SimpleGraph.Walk.cons (G70_adj_nbr v 0) p, by simp; omega⟩
      | succ c1 =>
        cases c1 with
        | zero =>
          rw [hc] at h
          obtain ⟨p, hp⟩ := ih (nbr v 1) h
          exact ⟨SimpleGraph.Walk.cons (G70_adj_nbr v 1) p, by simp; omega⟩
        | succ c2 =>
          cases c2 with
          | zero =>
            rw [hc] at h
            obtain ⟨p, hp⟩ := ih (nbr v 2) h
            exact ⟨SimpleGraph.Walk.cons (G70_adj_nbr v 2) p, by simp; omega⟩
          | succ c3 =>
            rw [hc] at h
            exact Bool.noConfusion h

private def rotNat (k v : Nat) : Nat :=
  (v / 7) * 7 + (v % 7 + k) % 7

private theorem rotNat_lt (k : Fin 7) (v : Fin 70) : rotNat k.val v.val < 70 := by
  have hv : v.val < 70 := v.isLt
  have h1 : v.val / 7 < 10 := by omega
  have h2 : (v.val % 7 + k.val) % 7 < 7 := Nat.mod_lt _ (by decide)
  unfold rotNat
  omega

private def rot (k : Fin 7) (v : Fin 70) : Fin 70 :=
  ⟨rotNat k.val v.val, rotNat_lt k v⟩

private theorem rot_nbr (k : Fin 7) (v : Fin 70) (i : Fin 3) :
    rot k (nbr v i) = nbr (rot k v) i := by
  apply Fin.ext
  change rotNat k.val (nbrNat v.val i.val) = nbrNat (rotNat k.val v.val) i.val
  have hdiv : rotNat k.val v.val / 7 = v.val / 7 := by
    unfold rotNat
    have hm : (v.val % 7 + k.val) % 7 < 7 := Nat.mod_lt _ (by decide)
    omega
  have hmod : rotNat k.val v.val % 7 = (v.val % 7 + k.val) % 7 := by
    unfold rotNat
    have hm : (v.val % 7 + k.val) % 7 < 7 := Nat.mod_lt _ (by decide)
    omega
  have hlift : ∀ d s : Nat, rotNat k.val (liftVert d (v.val % 7) s) =
      liftVert d ((v.val % 7 + k.val) % 7) s := by
    intro d s
    unfold rotNat liftVert
    have hm1 : (v.val % 7 + s) % 7 < 7 := Nat.mod_lt _ (by decide)
    have hd : (d * 7 + (v.val % 7 + s) % 7) / 7 = d := by omega
    have hr : (d * 7 + (v.val % 7 + s) % 7) % 7 = (v.val % 7 + s) % 7 := by omega
    rw [hd, hr]
    congr 1
    omega
  unfold nbrNat
  rw [hdiv, hmod]
  match i with
  | ⟨0, _⟩ => exact hlift _ _
  | ⟨1, _⟩ => exact hlift _ _
  | ⟨2, _⟩ => exact hlift _ _

private theorem rot_adj (k : Fin 7) {u v : Fin 70} (h : G70.Adj u v) :
    G70.Adj (rot k u) (rot k v) := by
  change adjBool u v = true at h
  change adjBool (rot k u) (rot k v) = true
  unfold adjBool at h ⊢
  simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
  rcases h with (h0 | h1) | h2
  · left; left; rw [← rot_nbr, h0]
  · left; right; rw [← rot_nbr, h1]
  · right; rw [← rot_nbr, h2]

private def rotHom (k : Fin 7) : G70 →g G70 where
  toFun := rot k
  map_rel' h := rot_adj k h

private theorem rot_add (k1 k2 : Fin 7) (v : Fin 70) :
    rot k1 (rot k2 v) = rot ⟨(k1.val + k2.val) % 7, Nat.mod_lt _ (by decide)⟩ v := by
  apply Fin.ext
  change rotNat k1.val (rotNat k2.val v.val) = rotNat ((k1.val + k2.val) % 7) v.val
  unfold rotNat
  have hm2 : (v.val % 7 + k2.val) % 7 < 7 := Nat.mod_lt _ (by decide)
  have hd : ((v.val / 7) * 7 + (v.val % 7 + k2.val) % 7) / 7 = v.val / 7 := by omega
  have hr : ((v.val / 7) * 7 + (v.val % 7 + k2.val) % 7) % 7 = (v.val % 7 + k2.val) % 7 := by omega
  rw [hd, hr]
  congr 1
  omega

private theorem rot_zero (v : Fin 70) : rot ⟨0, by decide⟩ v = v := by
  apply Fin.ext
  change rotNat 0 v.val = v.val
  unfold rotNat
  omega

private theorem G70_diam_le_five (u v : Fin 70) : ∃ p : G70.Walk u v, p.length ≤ 5 := by
  let b : Fin 10 := ⟨u.val / 7, by omega⟩
  let g : Fin 7 := ⟨u.val % 7, Nat.mod_lt _ (by decide)⟩
  let ginv : Fin 7 := ⟨(7 - g.val) % 7, Nat.mod_lt _ (by decide)⟩
  let w : Fin 70 := rot ginv v
  obtain ⟨q, hq⟩ := walk_from_reach b 5 w (reach5_all b w)
  have hu : rot g (rootOf b) = u := by
    apply Fin.ext
    change rotNat g.val (b.val * 7) = u.val
    unfold rotNat
    have hg : g.val < 7 := g.isLt
    have hb : b.val = u.val / 7 := rfl
    have hgv : g.val = u.val % 7 := rfl
    omega
  have hv : rot g w = v := by
    change rot g (rot ginv v) = v
    rw [rot_add]
    have hsum : (g.val + ginv.val) % 7 = 0 := by
      have hg : g.val < 7 := g.isLt
      change (g.val + (7 - g.val) % 7) % 7 = 0
      omega
    have hfin : (⟨(g.val + ginv.val) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = ⟨0, by decide⟩ :=
      Fin.ext hsum
    rw [hfin, rot_zero]
  let p0 : G70.Walk (rootOf b) w := q.reverse
  let p1 : G70.Walk (rot g (rootOf b)) (rot g w) := p0.map (rotHom g)
  have hp1 : p1.length ≤ 5 := by
    change (p0.map (rotHom g)).length ≤ 5
    rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_reverse]
    exact hq
  exact ⟨p1.copy hu hv, by simpa [SimpleGraph.Walk.length_copy] using hp1⟩

end CubicDiameterFiveProof

theorem BR.solution : Boundless.Problems.Curated.CubicDiameterFive.Lower :=
  ⟨CubicDiameterFiveProof.G70,
    CubicDiameterFiveProof.G70_deg_le_three,
    CubicDiameterFiveProof.G70_diam_le_five⟩
