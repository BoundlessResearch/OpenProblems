import Boundless.Problems.Curated.SchurSix
import Mathlib.Data.Nat.Bitwise

/-!
Proof of `Boundless.Problems.Curated.SchurSix.Lower`: `S(6) >= 537`.
Exhibits an explicit partition of `{1, ..., 537}` into 6 sum-free sets due to
Z. Chen, L. Zhu, and F. Long (arXiv:2610.31362, 2026), verified via bitmask shifts.
-/

namespace MathCoRam0026Lower

private def colChunk : ℕ → ℕ
  | 0 => 489546432539526711669198177498431593346911445576856640
  | 1 => 82037776528282739844644677219747244976599288405902628
  | 2 => 700635138971747179067971875999902471483027010076317202
  | 3 => 1094265527627906759108901939550125100896937906879715984
  | 4 => 1094639672047063470255962162250220845441956515845430125
  | 5 => 581686173165956931373511706151762795804862854290922285
  | 6 => 54023700293113459784377817649081771924654935939090965
  | 7 => 492492580359480724293346126825812267009356258890257627
  | 8 => 485324592141882912745114957824404271935913844623132
  | _ => 0

private def colNat (x : ℕ) : ℕ :=
  (colChunk (x / 60) >>> (3 * (x % 60))) &&& 7

private def colorFn (x : ℕ) : Fin 6 :=
  if h : colNat x < 6 then ⟨colNat x, h⟩ else 0

private def maskVal : ℕ → ℕ
  | 0 => ((252095054731578505859077328312428163282336914289045057438825734806683657705619456
            <<< 270) ||| 1659809970067143498435072654347144466093218774586527778)
  | 1 => ((129692684315664756595906633940338901240383117460875781979793868076157598143873024
            <<< 270) ||| 6277102858380199889003423496134168670360662753426578735300)
  | 2 => ((62093996172773507805968473585078875235732992405400021243883210335816951422517248
            <<< 270) ||| 25724160779479636942871892902651303879196399745483595081335560)
  | 3 => ((30402662294275722796074347523790239492662801490674431670511126328592579440934912
            <<< 270) ||| 12855554160396271446228763231074933505641183059401142935038992)
  | 4 => ((1754643397919971233949491315878031378314947294681505246011341387333632
            <<< 270) ||| 110427948956935490165889369469652007004066357915983138986930825917890560)
  | 5 => ((166153510677922819303150050904899583 <<< 270) |||
            1897137589953760596824265534513909054142190263765493617405837507837860950921183232)
  | _ => 0

private def allPow2 (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => p i
  | k + 1, i => allPow2 p k i && allPow2 p k (i + 2 ^ k)

private lemma allPow2_true {p : ℕ → Bool} :
    ∀ k lo i : ℕ, allPow2 p k lo = true → lo ≤ i → i < lo + 2 ^ k → p i = true
  | 0, lo, i, h, hlo, hhi => by
      have : i = lo := by omega
      subst this
      exact h
  | k + 1, lo, i, h, hlo, hhi => by
      simp only [allPow2, Bool.and_eq_true] at h
      by_cases hmid : i < lo + 2 ^ k
      · exact allPow2_true k lo i h.1 hlo hmid
      · have hlo' : lo + 2 ^ k ≤ i := by omega
        have hhi' : i < (lo + 2 ^ k) + 2 ^ k := by omega
        exact allPow2_true k (lo + 2 ^ k) i h.2 hlo' hhi'

private def checkMasks : Bool :=
  allPow2 (fun k =>
    if k < 6 then
      allPow2 (fun x =>
        if 1 ≤ x then
          if x ≤ 537 then
            if (maskVal k).testBit x then
              ((maskVal k >>> x) &&& maskVal k) == 0
            else true
          else true
        else true) 10 0
    else true) 3 0

private def checkColors : Bool :=
  allPow2 (fun x =>
    if 1 ≤ x then
      if x ≤ 537 then
        decide (colNat x < 6) && (maskVal (colNat x)).testBit x
      else true
    else true) 10 0

private lemma checkMasks_ok : checkMasks = true := by decide

private lemma checkColors_ok : checkColors = true := by decide

private lemma mask_sum_free {k x y : ℕ} (hk : k < 6) (hx1 : 1 ≤ x) (hx2 : x ≤ 537)
    (hmx : (maskVal k).testBit x = true) (hmy : (maskVal k).testBit y = true)
    (hmxy : (maskVal k).testBit (x + y) = true) : False := by
  have h1 : (if k < 6 then
      allPow2 (fun z =>
        if 1 ≤ z then
          if z ≤ 537 then
            if (maskVal k).testBit z then
              ((maskVal k >>> z) &&& maskVal k) == 0
            else true
          else true
        else true) 10 0
      else true) = true :=
    allPow2_true 3 0 k checkMasks_ok (Nat.zero_le k) (by omega)
  simp only [hk, ↓reduceIte] at h1
  have h2 : (if 1 ≤ x then
      if x ≤ 537 then
        if (maskVal k).testBit x then
          ((maskVal k >>> x) &&& maskVal k) == 0
        else true
      else true
      else true) = true :=
    allPow2_true 10 0 x h1 (Nat.zero_le x) (by omega)
  simp only [hx1, hx2, ↓reduceIte, hmx, beq_iff_eq] at h2
  have hbit : (((maskVal k >>> x) &&& maskVal k).testBit y) = false := by
    rw [h2, Nat.zero_testBit]
  rw [Nat.testBit_and, Nat.testBit_shiftRight, hmxy, hmy] at hbit
  exact Bool.false_ne_true hbit.symm

private lemma color_mem_mask {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ 537) :
    colNat x < 6 ∧ (maskVal (colNat x)).testBit x = true := by
  have h1 : (if 1 ≤ x then
      if x ≤ 537 then
        decide (colNat x < 6) && (maskVal (colNat x)).testBit x
      else true
      else true) = true :=
    allPow2_true 10 0 x checkColors_ok (Nat.zero_le x) (by omega)
  simp only [hx1, hx2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1

theorem lower_proof : Boundless.Problems.Curated.SchurSix.Lower := by
  refine ⟨colorFn, fun x y hx hy hxy hEq => ?_⟩
  have hx537 : x ≤ 537 := by omega
  have hy537 : y ≤ 537 := by omega
  have hxy1 : 1 ≤ x + y := by omega
  obtain ⟨hkx, hmx⟩ := color_mem_mask hx hx537
  obtain ⟨hky, hmy⟩ := color_mem_mask hy hy537
  obtain ⟨hkxy, hmxy⟩ := color_mem_mask hxy1 hxy
  have hc1 : (colorFn x).val = (colorFn y).val := congrArg Fin.val hEq.1
  have hc2 : (colorFn y).val = (colorFn (x + y)).val := congrArg Fin.val hEq.2
  simp only [colorFn, hkx, hky, hkxy, ↓reduceDIte] at hc1 hc2
  rw [← hc1] at hmy
  rw [← hc2, ← hc1] at hmxy
  exact mask_sum_free hkx hx hx537 hmx hmy hmxy

end MathCoRam0026Lower

theorem BR.solution : Boundless.Problems.Curated.SchurSix.Lower :=
  MathCoRam0026Lower.lower_proof
