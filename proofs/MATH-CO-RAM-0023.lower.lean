import Boundless.Problems.Curated.RamseyThreeTen

namespace R310T

def nbrs : List Nat := [8665465938, 17330931845, 138782314762, 2686722580, 347926446121, 17718973008, 69831237793, 2223522114, 279323903620, 146298439976, 71408568577, 4336948738, 283551803428, 154754240584, 1344545936, 17450993921, 70334452226, 2189762596, 279257432136, 8725496976, 279259390468, 77448921128, 429775717440, 70351194241, 139629695234, 9210824784, 154787909761, 35771654402, 71542292996, 38965150760, 294347948100, 5654054024, 148714555664, 55870755329, 78454497314, 490297360384, 51818595408, 38742794756, 35438989584]

def nb (v : Nat) : Nat := nbrs.getD v 0

def ok : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, k => k != 0
  | r+1, pos, cand, k =>
    if k = 0 then false else if r + 1 < k then true else
    if cand.testBit pos then
      ok r (pos+1) (cand &&& (549755813887 ^^^ nb pos)) (k-1) && ok r (pos+1) cand k
    else ok r (pos+1) cand k

theorem len_le : ∀ (r a : Nat) (L : List Nat), L.Nodup → (∀ x ∈ L, a ≤ x ∧ x < a + r) →
    L.length ≤ r := by
  intro r
  induction r with
  | zero =>
    intro a L _ h
    cases L with
    | nil => simp
    | cons x t => have := h x (by simp); omega
  | succ r ih =>
    intro a L hnd h
    have h1 : (L.erase a).length ≤ r := by
      apply ih (a+1) _ (hnd.erase a)
      intro x hx
      rw [hnd.mem_erase_iff] at hx
      have := h x hx.2
      omega
    have h2 : L.length ≤ (L.erase a).length + 1 := by
      rw [List.length_erase]
      split <;> omega
    omega


theorem M_bit (x : Nat) (hx : x < 39) : (549755813887 : Nat).testBit x = true := by
  have : (549755813887 : Nat) = 2 ^ 39 - 1 := by decide
  rw [this, Nat.testBit_two_pow_sub_one]
  simpa using hx

theorem ok_false : ∀ (r pos cand k : Nat) (L : List Nat), L.Nodup →
    (∀ x ∈ L, pos ≤ x ∧ x < pos + r ∧ x < 39 ∧ cand.testBit x = true) →
    (∀ x ∈ L, ∀ y ∈ L, (nb x).testBit y = false) → k ≤ L.length → ok r pos cand k = false := by
  intro r
  induction r with
  | zero =>
    intro pos cand k L _ hm _ hk
    cases L with
    | nil => simp at hk; subst hk; simp [ok]
    | cons x t => have := hm x (by simp); omega
  | succ r ih =>
    intro pos cand k L hnd hm hp hk
    have hlen : L.length ≤ r + 1 := len_le (r+1) pos L hnd (fun x hx => by have := hm x hx; omega)
    by_cases hk0 : k = 0
    · subst hk0; simp [ok]
    by_cases hpos : pos ∈ L
    · have hc : cand.testBit pos = true := (hm pos hpos).2.2.2
      have hA : ok r (pos+1) (cand &&& (549755813887 ^^^ nb pos)) (k-1) = false := by
        apply ih (pos+1) _ (k-1) (L.erase pos) (hnd.erase pos)
        · intro x hx
          rw [hnd.mem_erase_iff] at hx
          obtain ⟨h1, h2, h3, h4⟩ := hm x hx.2
          refine ⟨by omega, by omega, h3, ?_⟩
          rw [Nat.testBit_and, Nat.testBit_xor, M_bit x h3, h4, hp pos hpos x hx.2]
          rfl
        · intro x hx y hy
          exact hp x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy)
        · rw [List.length_erase_of_mem hpos]; omega
      have hnl : ¬ (r + 1 < k) := by omega
      simp only [ok, hk0, hc, hA, hnl]
      simp
    · have hB : ok r (pos+1) cand k = false := by
        apply ih (pos+1) cand k L hnd _ hp hk
        intro x hx
        obtain ⟨h1, h2, h3, h4⟩ := hm x hx
        have : x ≠ pos := fun h => hpos (h ▸ hx)
        exact ⟨by omega, by omega, h3, h4⟩
      have hnl : ¬ (r + 1 < k) := by omega
      simp only [ok, hk0, hB, hnl]
      split <;> simp


theorem ok_in (r pos cand k c1 : Nat) (hk : ¬ (r + 1 < k + 1)) (hb : cand.testBit pos = true)
    (hc : cand &&& (549755813887 ^^^ nb pos) = c1)
    (h1 : ok r (pos+1) c1 k = true) (h2 : ok r (pos+1) cand (k+1) = true) :
    ok (r+1) pos cand (k+1) = true := by
  subst hc
  simp only [ok, hk, hb, Nat.add_sub_cancel, h1, h2]
  simp

theorem ok_out (r pos cand k : Nat) (hk : ¬ (r + 1 < k + 1)) (hb : cand.testBit pos = false)
    (h2 : ok r (pos+1) cand (k+1) = true) :
    ok (r+1) pos cand (k+1) = true := by
  simp only [ok, hk, hb, h2]
  simp

theorem t6 : ok 33 6 384589195429 7 = true := by decide +kernel

theorem t9 : ok 31 8 400160008869 7 = true := by decide +kernel

theorem t12 : ok 29 10 402307965573 7 = true := by decide +kernel

theorem t15 : ok 27 12 397979510949 7 = true := by decide +kernel

theorem t16 : ok 27 12 402308033189 8 = true := by decide +kernel

theorem t14 : ok 28 11 402308033189 8 = true :=
  ok_in 27 11 402308033189 7 397979510949 (by decide) (by decide) (by decide +kernel) t15 t16

theorem t13 : ok 29 10 402308033189 8 = true :=
  ok_out 28 10 402308033189 7 (by decide) (by decide +kernel) t14

theorem t11 : ok 30 9 402308033189 8 = true :=
  ok_in 29 9 402308033189 7 402307965573 (by decide) (by decide) (by decide +kernel) t12 t13

theorem t10 : ok 31 8 402308033189 8 = true :=
  ok_out 30 8 402308033189 7 (by decide) (by decide +kernel) t11

theorem t8 : ok 32 7 402308033189 8 = true :=
  ok_in 31 7 402308033189 7 400160008869 (by decide) (by decide) (by decide +kernel) t9 t10

theorem t7 : ok 33 6 402308033189 8 = true :=
  ok_out 32 6 402308033189 7 (by decide) (by decide +kernel) t8

theorem t5 : ok 34 5 402308033189 8 = true :=
  ok_in 33 5 402308033189 7 384589195429 (by decide) (by decide) (by decide +kernel) t6 t7

theorem t4 : ok 35 4 402308033189 8 = true :=
  ok_out 34 4 402308033189 7 (by decide) (by decide +kernel) t5

theorem t3 : ok 36 3 402308033189 8 = true :=
  ok_out 35 3 402308033189 7 (by decide) (by decide +kernel) t4

theorem t22 : ok 31 8 521223080105 6 = true := by decide +kernel

theorem t23 : ok 31 8 521223621033 7 = true := by decide +kernel

theorem t21 : ok 32 7 521223621033 7 = true :=
  ok_in 31 7 521223621033 6 521223080105 (by decide) (by decide) (by decide +kernel) t22 t23

theorem t20 : ok 33 6 521223621033 7 = true :=
  ok_out 32 6 521223621033 6 (by decide) (by decide +kernel) t21

theorem t26 : ok 31 8 538403084457 7 = true := by decide +kernel

theorem t28 : ok 30 9 259079756073 7 = true := by decide +kernel

theorem t32 : ok 27 12 534075099561 7 = true := by decide +kernel

theorem t33 : ok 27 12 538403625385 8 = true := by decide +kernel

theorem t31 : ok 28 11 538403625385 8 = true :=
  ok_in 27 11 538403625385 7 534075099561 (by decide) (by decide) (by decide +kernel) t32 t33

theorem t30 : ok 29 10 538403625385 8 = true :=
  ok_out 28 10 538403625385 7 (by decide) (by decide +kernel) t31

theorem t29 : ok 30 9 538403625385 8 = true :=
  ok_out 29 9 538403625385 7 (by decide) (by decide +kernel) t30

theorem t27 : ok 31 8 538403625385 8 = true :=
  ok_in 30 8 538403625385 7 259079756073 (by decide) (by decide) (by decide +kernel) t28 t29

theorem t25 : ok 32 7 538403625385 8 = true :=
  ok_in 31 7 538403625385 7 538403084457 (by decide) (by decide) (by decide +kernel) t26 t27

theorem t24 : ok 33 6 538403625385 8 = true :=
  ok_out 32 6 538403625385 7 (by decide) (by decide +kernel) t25

theorem t19 : ok 34 5 538403625385 8 = true :=
  ok_in 33 5 538403625385 7 521223621033 (by decide) (by decide) (by decide +kernel) t20 t24

theorem t18 : ok 35 4 538403625385 8 = true :=
  ok_out 34 4 538403625385 7 (by decide) (by decide +kernel) t19

theorem t38 : ok 31 8 521223350445 7 = true := by decide +kernel

theorem t40 : ok 30 9 244047505705 7 = true := by decide +kernel

theorem t44 : ok 27 12 519042853293 7 = true := by decide +kernel

theorem t45 : ok 27 12 523371375021 8 = true := by decide +kernel

theorem t43 : ok 28 11 523371375021 8 = true :=
  ok_in 27 11 523371375021 7 519042853293 (by decide) (by decide) (by decide +kernel) t44 t45

theorem t42 : ok 29 10 523371375021 8 = true :=
  ok_out 28 10 523371375021 7 (by decide) (by decide +kernel) t43

theorem t41 : ok 30 9 523371375021 8 = true :=
  ok_out 29 9 523371375021 7 (by decide) (by decide +kernel) t42

theorem t39 : ok 31 8 523371375021 8 = true :=
  ok_in 30 8 523371375021 7 244047505705 (by decide) (by decide) (by decide +kernel) t40 t41

theorem t37 : ok 32 7 523371375021 8 = true :=
  ok_in 31 7 523371375021 7 521223350445 (by decide) (by decide) (by decide +kernel) t38 t39

theorem t36 : ok 33 6 523371375021 8 = true :=
  ok_out 32 6 523371375021 7 (by decide) (by decide +kernel) t37

theorem t50 : ok 29 10 401233818245 7 = true := by decide +kernel

theorem t53 : ok 27 12 534613797037 7 = true := by decide +kernel

theorem t55 : ok 26 13 264047563401 7 = true := by decide +kernel

theorem t56 : ok 26 13 538942323373 8 = true := by decide +kernel

theorem t54 : ok 27 12 538942323373 8 = true :=
  ok_in 26 12 538942323373 7 264047563401 (by decide) (by decide) (by decide +kernel) t55 t56

theorem t52 : ok 28 11 538942323373 8 = true :=
  ok_in 27 11 538942323373 7 534613797037 (by decide) (by decide) (by decide +kernel) t53 t54

theorem t51 : ok 29 10 538942323373 8 = true :=
  ok_out 28 10 538942323373 7 (by decide) (by decide +kernel) t52

theorem t49 : ok 30 9 538942323373 8 = true :=
  ok_in 29 9 538942323373 7 401233818245 (by decide) (by decide) (by decide +kernel) t50 t51

theorem t48 : ok 31 8 538942323373 8 = true :=
  ok_out 30 8 538942323373 7 (by decide) (by decide +kernel) t49

theorem t61 : ok 27 12 261732919593 7 = true := by decide +kernel

theorem t63 : ok 26 13 261766402313 7 = true := by decide +kernel

theorem t64 : ok 26 13 261766478121 8 = true := by decide +kernel

theorem t62 : ok 27 12 261766478121 8 = true :=
  ok_in 26 12 261766478121 7 261766402313 (by decide) (by decide) (by decide +kernel) t63 t64

theorem t60 : ok 28 11 261766478121 8 = true :=
  ok_in 27 11 261766478121 7 261732919593 (by decide) (by decide) (by decide +kernel) t61 t62

theorem t59 : ok 29 10 261766478121 8 = true :=
  ok_out 28 10 261766478121 7 (by decide) (by decide +kernel) t60

theorem t58 : ok 30 9 261766478121 8 = true :=
  ok_out 29 9 261766478121 7 (by decide) (by decide +kernel) t59

theorem t69 : ok 26 13 128487150209 7 = true := by decide +kernel

theorem t70 : ok 26 13 403381842565 8 = true := by decide +kernel

theorem t68 : ok 27 12 403381842565 8 = true :=
  ok_in 26 12 403381842565 7 128487150209 (by decide) (by decide) (by decide +kernel) t69 t70

theorem t67 : ok 28 11 403381842565 8 = true :=
  ok_out 27 11 403381842565 7 (by decide) (by decide +kernel) t68

theorem t66 : ok 29 10 403381842565 8 = true :=
  ok_out 28 10 403381842565 7 (by decide) (by decide +kernel) t67

theorem t73 : ok 27 12 536761821613 8 = true := by decide +kernel

theorem t75 : ok 26 13 266195587977 8 = true := by decide +kernel

theorem t77 : ok 25 14 386336107429 8 = true := by decide +kernel

theorem t78 : ok 25 14 541090347949 9 = true := by decide +kernel

theorem t76 : ok 26 13 541090347949 9 = true :=
  ok_in 25 13 541090347949 8 386336107429 (by decide) (by decide) (by decide +kernel) t77 t78

theorem t74 : ok 27 12 541090347949 9 = true :=
  ok_in 26 12 541090347949 8 266195587977 (by decide) (by decide) (by decide +kernel) t75 t76

theorem t72 : ok 28 11 541090347949 9 = true :=
  ok_in 27 11 541090347949 8 536761821613 (by decide) (by decide) (by decide +kernel) t73 t74

theorem t71 : ok 29 10 541090347949 9 = true :=
  ok_out 28 10 541090347949 8 (by decide) (by decide +kernel) t72

theorem t65 : ok 30 9 541090347949 9 = true :=
  ok_in 29 9 541090347949 8 403381842565 (by decide) (by decide) (by decide +kernel) t66 t71

theorem t57 : ok 31 8 541090347949 9 = true :=
  ok_in 30 8 541090347949 8 261766478121 (by decide) (by decide) (by decide +kernel) t58 t65

theorem t47 : ok 32 7 541090347949 9 = true :=
  ok_in 31 7 541090347949 8 538942323373 (by decide) (by decide) (by decide +kernel) t48 t57

theorem t46 : ok 33 6 541090347949 9 = true :=
  ok_out 32 6 541090347949 8 (by decide) (by decide +kernel) t47

theorem t35 : ok 34 5 541090347949 9 = true :=
  ok_in 33 5 541090347949 8 523371375021 (by decide) (by decide) (by decide +kernel) t36 t46

theorem t34 : ok 35 4 541090347949 9 = true :=
  ok_out 34 4 541090347949 8 (by decide) (by decide +kernel) t35

theorem t17 : ok 36 3 541090347949 9 = true :=
  ok_in 35 3 541090347949 8 538403625385 (by decide) (by decide) (by decide +kernel) t18 t34

theorem t2 : ok 37 2 541090347949 9 = true :=
  ok_in 36 2 541090347949 8 402308033189 (by decide) (by decide) (by decide +kernel) t3 t17

theorem t1 : ok 38 1 541090347949 9 = true :=
  ok_out 37 1 541090347949 8 (by decide) (by decide +kernel) t2

theorem t84 : ok 33 6 529738024234 7 = true := by decide +kernel

theorem t86 : ok 32 7 459907192138 7 = true := by decide +kernel

theorem t89 : ok 30 9 250565251434 7 = true := by decide +kernel

theorem t92 : ok 28 11 461013947498 7 = true := by decide +kernel

theorem t95 : ok 26 13 246203209034 7 = true := by decide +kernel

theorem t96 : ok 26 13 529738159466 8 = true := by decide +kernel

theorem t94 : ok 27 12 529738159466 8 = true :=
  ok_in 26 12 529738159466 7 246203209034 (by decide) (by decide) (by decide +kernel) t95 t96

theorem t93 : ok 28 11 529738159466 8 = true :=
  ok_out 27 11 529738159466 7 (by decide) (by decide +kernel) t94

theorem t91 : ok 29 10 529738159466 8 = true :=
  ok_in 28 10 529738159466 7 461013947498 (by decide) (by decide) (by decide +kernel) t92 t93

theorem t90 : ok 30 9 529738159466 8 = true :=
  ok_out 29 9 529738159466 7 (by decide) (by decide +kernel) t91

theorem t88 : ok 31 8 529738159466 8 = true :=
  ok_in 30 8 529738159466 7 250565251434 (by decide) (by decide) (by decide +kernel) t89 t90

theorem t87 : ok 32 7 529738159466 8 = true :=
  ok_out 31 7 529738159466 7 (by decide) (by decide +kernel) t88

theorem t85 : ok 33 6 529738159466 8 = true :=
  ok_in 32 6 529738159466 7 459907192138 (by decide) (by decide) (by decide +kernel) t86 t87

theorem t83 : ok 34 5 529738159466 8 = true :=
  ok_in 33 5 529738159466 7 529738024234 (by decide) (by decide) (by decide +kernel) t84 t85

theorem t82 : ok 35 4 529738159466 8 = true :=
  ok_out 34 4 529738159466 7 (by decide) (by decide +kernel) t83

theorem t100 : ok 32 7 183420229458 7 = true := by decide +kernel

theorem t103 : ok 30 9 184498401618 7 = true := by decide +kernel

theorem t105 : ok 29 10 38200063570 7 = true := by decide +kernel

theorem t107 : ok 28 11 181809886802 7 = true := by decide +kernel

theorem t110 : ok 26 13 175841384274 7 = true := by decide +kernel

theorem t111 : ok 26 13 184498435922 8 = true := by decide +kernel

theorem t109 : ok 27 12 184498435922 8 = true :=
  ok_in 26 12 184498435922 7 175841384274 (by decide) (by decide) (by decide +kernel) t110 t111

theorem t108 : ok 28 11 184498435922 8 = true :=
  ok_out 27 11 184498435922 7 (by decide) (by decide +kernel) t109

theorem t106 : ok 29 10 184498435922 8 = true :=
  ok_in 28 10 184498435922 7 181809886802 (by decide) (by decide) (by decide +kernel) t107 t108

theorem t104 : ok 30 9 184498435922 8 = true :=
  ok_in 29 9 184498435922 7 38200063570 (by decide) (by decide) (by decide +kernel) t105 t106

theorem t102 : ok 31 8 184498435922 8 = true :=
  ok_in 30 8 184498435922 7 184498401618 (by decide) (by decide) (by decide +kernel) t103 t104

theorem t101 : ok 32 7 184498435922 8 = true :=
  ok_out 31 7 184498435922 7 (by decide) (by decide +kernel) t102

theorem t99 : ok 33 6 184498435922 8 = true :=
  ok_in 32 6 184498435922 7 183420229458 (by decide) (by decide) (by decide +kernel) t100 t101

theorem t98 : ok 34 5 184498435922 8 = true :=
  ok_out 33 5 184498435922 7 (by decide) (by decide +kernel) t99

theorem t116 : ok 30 9 252712870186 7 = true := by decide +kernel

theorem t119 : ok 28 11 461014082602 7 = true := by decide +kernel

theorem t123 : ok 25 14 394445759778 7 = true := by decide +kernel

theorem t124 : ok 25 14 531885778218 8 = true := by decide +kernel

theorem t122 : ok 26 13 531885778218 8 = true :=
  ok_in 25 13 531885778218 7 394445759778 (by decide) (by decide) (by decide +kernel) t123 t124

theorem t121 : ok 27 12 531885778218 8 = true :=
  ok_out 26 12 531885778218 7 (by decide) (by decide +kernel) t122

theorem t120 : ok 28 11 531885778218 8 = true :=
  ok_out 27 11 531885778218 7 (by decide) (by decide +kernel) t121

theorem t118 : ok 29 10 531885778218 8 = true :=
  ok_in 28 10 531885778218 7 461014082602 (by decide) (by decide) (by decide +kernel) t119 t120

theorem t117 : ok 30 9 531885778218 8 = true :=
  ok_out 29 9 531885778218 7 (by decide) (by decide +kernel) t118

theorem t115 : ok 31 8 531885778218 8 = true :=
  ok_in 30 8 531885778218 7 252712870186 (by decide) (by decide) (by decide +kernel) t116 t117

theorem t114 : ok 32 7 531885778218 8 = true :=
  ok_out 31 7 531885778218 7 (by decide) (by decide +kernel) t115

theorem t113 : ok 33 6 531885778218 8 = true :=
  ok_out 32 6 531885778218 7 (by decide) (by decide +kernel) t114

theorem t128 : ok 30 9 183420735834 7 = true := by decide +kernel

theorem t130 : ok 29 10 316295272018 7 = true := by decide +kernel

theorem t131 : ok 29 10 462593644378 8 = true := by decide +kernel

theorem t129 : ok 30 9 462593644378 8 = true :=
  ok_in 29 9 462593644378 7 316295272018 (by decide) (by decide) (by decide +kernel) t130 t131

theorem t127 : ok 31 8 462593644378 8 = true :=
  ok_in 30 8 462593644378 7 183420735834 (by decide) (by decide) (by decide +kernel) t128 t129

theorem t126 : ok 32 7 462593644378 8 = true :=
  ok_out 31 7 462593644378 7 (by decide) (by decide +kernel) t127

theorem t138 : ok 26 13 244594921818 7 = true := by decide +kernel

theorem t140 : ok 25 14 115811819826 7 = true := by decide +kernel

theorem t141 : ok 25 14 253251973498 8 = true := by decide +kernel

theorem t139 : ok 26 13 253251973498 8 = true :=
  ok_in 25 13 253251973498 7 115811819826 (by decide) (by decide) (by decide +kernel) t140 t141

theorem t137 : ok 27 12 253251973498 8 = true :=
  ok_in 26 12 253251973498 7 244594921818 (by decide) (by decide) (by decide +kernel) t138 t139

theorem t136 : ok 28 11 253251973498 8 = true :=
  ok_out 27 11 253251973498 7 (by decide) (by decide +kernel) t137

theorem t135 : ok 29 10 253251973498 8 = true :=
  ok_out 28 10 253251973498 7 (by decide) (by decide +kernel) t136

theorem t134 : ok 30 9 253251973498 8 = true :=
  ok_out 29 9 253251973498 7 (by decide) (by decide +kernel) t135

theorem t144 : ok 28 11 314717943378 7 = true := by decide +kernel

theorem t147 : ok 26 13 111181485650 7 = true := by decide +kernel

theorem t149 : ok 25 14 386126358034 7 = true := by decide +kernel

theorem t150 : ok 25 14 386126509650 8 = true := by decide +kernel

theorem t148 : ok 26 13 386126509650 8 = true :=
  ok_in 25 13 386126509650 7 386126358034 (by decide) (by decide) (by decide +kernel) t149 t150

theorem t146 : ok 27 12 386126509650 8 = true :=
  ok_in 26 12 386126509650 7 111181485650 (by decide) (by decide) (by decide +kernel) t147 t148

theorem t145 : ok 28 11 386126509650 8 = true :=
  ok_out 27 11 386126509650 7 (by decide) (by decide +kernel) t146

theorem t143 : ok 29 10 386126509650 8 = true :=
  ok_in 28 10 386126509650 7 314717943378 (by decide) (by decide) (by decide +kernel) t144 t145

theorem t152 : ok 28 11 461016315514 8 = true := by decide +kernel

theorem t155 : ok 26 13 248889923418 8 = true := by decide +kernel

theorem t157 : ok 25 14 394984728370 8 = true := by decide +kernel

theorem t159 : ok 24 15 531080336234 8 = true := by decide +kernel

theorem t160 : ok 24 15 532424882042 9 = true := by decide +kernel

theorem t158 : ok 25 14 532424882042 9 = true :=
  ok_in 24 14 532424882042 8 531080336234 (by decide) (by decide) (by decide +kernel) t159 t160

theorem t156 : ok 26 13 532424882042 9 = true :=
  ok_in 25 13 532424882042 8 394984728370 (by decide) (by decide) (by decide +kernel) t157 t158

theorem t154 : ok 27 12 532424882042 9 = true :=
  ok_in 26 12 532424882042 8 248889923418 (by decide) (by decide) (by decide +kernel) t155 t156

theorem t153 : ok 28 11 532424882042 9 = true :=
  ok_out 27 11 532424882042 8 (by decide) (by decide +kernel) t154

theorem t151 : ok 29 10 532424882042 9 = true :=
  ok_in 28 10 532424882042 8 461016315514 (by decide) (by decide) (by decide +kernel) t152 t153

theorem t142 : ok 30 9 532424882042 9 = true :=
  ok_in 29 9 532424882042 8 386126509650 (by decide) (by decide) (by decide +kernel) t143 t151

theorem t133 : ok 31 8 532424882042 9 = true :=
  ok_in 30 8 532424882042 8 253251973498 (by decide) (by decide) (by decide +kernel) t134 t142

theorem t132 : ok 32 7 532424882042 9 = true :=
  ok_out 31 7 532424882042 8 (by decide) (by decide +kernel) t133

theorem t125 : ok 33 6 532424882042 9 = true :=
  ok_in 32 6 532424882042 8 462593644378 (by decide) (by decide) (by decide +kernel) t126 t132

theorem t112 : ok 34 5 532424882042 9 = true :=
  ok_in 33 5 532424882042 8 531885778218 (by decide) (by decide) (by decide +kernel) t113 t125

theorem t97 : ok 35 4 532424882042 9 = true :=
  ok_in 34 4 532424882042 8 184498435922 (by decide) (by decide) (by decide +kernel) t98 t112

theorem t81 : ok 36 3 532424882042 9 = true :=
  ok_in 35 3 532424882042 8 529738159466 (by decide) (by decide) (by decide +kernel) t82 t97

theorem t80 : ok 37 2 532424882042 9 = true :=
  ok_out 36 2 532424882042 8 (by decide) (by decide +kernel) t81

theorem t166 : ok 32 7 63042588244 7 = true := by decide +kernel

theorem t168 : ok 31 8 60824071828 7 = true := by decide +kernel

theorem t171 : ok 29 10 54457050836 7 = true := by decide +kernel

theorem t173 : ok 28 11 60358502100 7 = true := by decide +kernel

theorem t175 : ok 27 12 63038630100 7 = true := by decide +kernel

theorem t176 : ok 27 12 63047053012 8 = true := by decide +kernel

theorem t174 : ok 28 11 63047053012 8 = true :=
  ok_in 27 11 63047053012 7 63038630100 (by decide) (by decide) (by decide +kernel) t175 t176

theorem t172 : ok 29 10 63047053012 8 = true :=
  ok_in 28 10 63047053012 7 60358502100 (by decide) (by decide) (by decide +kernel) t173 t174

theorem t170 : ok 30 9 63047053012 8 = true :=
  ok_in 29 9 63047053012 7 54457050836 (by decide) (by decide) (by decide +kernel) t171 t172

theorem t169 : ok 31 8 63047053012 8 = true :=
  ok_out 30 8 63047053012 7 (by decide) (by decide +kernel) t170

theorem t167 : ok 32 7 63047053012 8 = true :=
  ok_in 31 7 63047053012 7 60824071828 (by decide) (by decide) (by decide +kernel) t168 t169

theorem t165 : ok 33 6 63047053012 8 = true :=
  ok_in 32 6 63047053012 7 63042588244 (by decide) (by decide) (by decide +kernel) t166 t167

theorem t164 : ok 34 5 63047053012 8 = true :=
  ok_out 33 5 63047053012 7 (by decide) (by decide +kernel) t165

theorem t180 : ok 31 8 391031139493 7 = true := by decide +kernel

theorem t184 : ok 28 11 322382963876 7 = true := by decide +kernel

theorem t186 : ok 27 12 388917717157 7 = true := by decide +kernel

theorem t189 : ok 25 14 393120427173 7 = true := by decide +kernel

theorem t190 : ok 25 14 393254661285 8 = true := by decide +kernel

theorem t188 : ok 26 13 393254661285 8 = true :=
  ok_in 25 13 393254661285 7 393120427173 (by decide) (by decide) (by decide +kernel) t189 t190

theorem t187 : ok 27 12 393254661285 8 = true :=
  ok_out 26 12 393254661285 7 (by decide) (by decide +kernel) t188

theorem t185 : ok 28 11 393254661285 8 = true :=
  ok_in 27 11 393254661285 7 388917717157 (by decide) (by decide) (by decide +kernel) t186 t187

theorem t183 : ok 29 10 393254661285 8 = true :=
  ok_in 28 10 393254661285 7 322382963876 (by decide) (by decide) (by decide +kernel) t184 t185

theorem t182 : ok 30 9 393254661285 8 = true :=
  ok_out 29 9 393254661285 7 (by decide) (by decide +kernel) t183

theorem t181 : ok 31 8 393254661285 8 = true :=
  ok_out 30 8 393254661285 7 (by decide) (by decide +kernel) t182

theorem t179 : ok 32 7 393254661285 8 = true :=
  ok_in 31 7 393254661285 7 391031139493 (by decide) (by decide) (by decide +kernel) t180 t181

theorem t178 : ok 33 6 393254661285 8 = true :=
  ok_out 32 6 393254661285 7 (by decide) (by decide +kernel) t179

theorem t195 : ok 29 10 333626000980 7 = true := by decide +kernel

theorem t197 : ok 28 11 339531105876 7 = true := by decide +kernel

theorem t198 : ok 28 11 342216003156 8 = true := by decide +kernel

theorem t196 : ok 29 10 342216003156 8 = true :=
  ok_in 28 10 342216003156 7 339531105876 (by decide) (by decide) (by decide +kernel) t197 t198

theorem t194 : ok 30 9 342216003156 8 = true :=
  ok_in 29 9 342216003156 7 333626000980 (by decide) (by decide) (by decide +kernel) t195 t196

theorem t193 : ok 31 8 342216003156 8 = true :=
  ok_out 30 8 342216003156 7 (by decide) (by decide +kernel) t194

theorem t192 : ok 32 7 342216003156 8 = true :=
  ok_out 31 7 342216003156 7 (by decide) (by decide +kernel) t193

theorem t202 : ok 29 10 400159975061 7 = true := by decide +kernel

theorem t203 : ok 29 10 408749977269 8 = true := by decide +kernel

theorem t201 : ok 30 9 408749977269 8 = true :=
  ok_in 29 9 408749977269 7 400159975061 (by decide) (by decide) (by decide +kernel) t202 t203

theorem t200 : ok 31 8 408749977269 8 = true :=
  ok_out 30 8 408749977269 7 (by decide) (by decide +kernel) t201

theorem t207 : ok 28 11 330974930644 7 = true := by decide +kernel

theorem t211 : ok 25 14 385069393557 7 = true := by decide +kernel

theorem t212 : ok 25 14 402383496917 8 = true := by decide +kernel

theorem t210 : ok 26 13 402383496917 8 = true :=
  ok_in 25 13 402383496917 7 385069393557 (by decide) (by decide) (by decide +kernel) t211 t212

theorem t209 : ok 27 12 402383496917 8 = true :=
  ok_out 26 12 402383496917 7 (by decide) (by decide +kernel) t210

theorem t208 : ok 28 11 402383496917 8 = true :=
  ok_out 27 11 402383496917 7 (by decide) (by decide +kernel) t209

theorem t206 : ok 29 10 402383496917 8 = true :=
  ok_in 28 10 402383496917 7 330974930644 (by decide) (by decide) (by decide +kernel) t207 t208

theorem t214 : ok 28 11 339564930804 8 = true := by decide +kernel

theorem t216 : ok 27 12 406636554485 8 = true := by decide +kernel

theorem t219 : ok 25 14 393659395765 8 = true := by decide +kernel

theorem t221 : ok 24 15 410971130469 8 = true := by decide +kernel

theorem t222 : ok 24 15 410973499125 9 = true := by decide +kernel

theorem t220 : ok 25 14 410973499125 9 = true :=
  ok_in 24 14 410973499125 8 410971130469 (by decide) (by decide) (by decide +kernel) t221 t222

theorem t218 : ok 26 13 410973499125 9 = true :=
  ok_in 25 13 410973499125 8 393659395765 (by decide) (by decide) (by decide +kernel) t219 t220

theorem t217 : ok 27 12 410973499125 9 = true :=
  ok_out 26 12 410973499125 8 (by decide) (by decide +kernel) t218

theorem t215 : ok 28 11 410973499125 9 = true :=
  ok_in 27 11 410973499125 8 406636554485 (by decide) (by decide) (by decide +kernel) t216 t217

theorem t213 : ok 29 10 410973499125 9 = true :=
  ok_in 28 10 410973499125 8 339564930804 (by decide) (by decide) (by decide +kernel) t214 t215

theorem t205 : ok 30 9 410973499125 9 = true :=
  ok_in 29 9 410973499125 8 402383496917 (by decide) (by decide) (by decide +kernel) t206 t213

theorem t204 : ok 31 8 410973499125 9 = true :=
  ok_out 30 8 410973499125 8 (by decide) (by decide +kernel) t205

theorem t199 : ok 32 7 410973499125 9 = true :=
  ok_in 31 7 410973499125 8 408749977269 (by decide) (by decide) (by decide +kernel) t200 t204

theorem t191 : ok 33 6 410973499125 9 = true :=
  ok_in 32 6 410973499125 8 342216003156 (by decide) (by decide) (by decide +kernel) t192 t199

theorem t177 : ok 34 5 410973499125 9 = true :=
  ok_in 33 5 410973499125 8 393254661285 (by decide) (by decide) (by decide +kernel) t178 t191

theorem t163 : ok 35 4 410973499125 9 = true :=
  ok_in 34 4 410973499125 8 63047053012 (by decide) (by decide) (by decide +kernel) t164 t177

theorem t162 : ok 36 3 410973499125 9 = true :=
  ok_out 35 3 410973499125 8 (by decide) (by decide +kernel) t163

theorem t228 : ok 31 8 529813048489 7 = true := by decide +kernel

theorem t230 : ok 30 9 250565183787 7 = true := by decide +kernel

theorem t233 : ok 28 11 461164872874 7 = true := by decide +kernel

theorem t235 : ok 27 12 525552142761 7 = true := by decide +kernel

theorem t236 : ok 27 12 529889086891 8 = true := by decide +kernel

theorem t234 : ok 28 11 529889086891 8 = true :=
  ok_in 27 11 529889086891 7 525552142761 (by decide) (by decide) (by decide +kernel) t235 t236

theorem t232 : ok 29 10 529889086891 8 = true :=
  ok_in 28 10 529889086891 7 461164872874 (by decide) (by decide) (by decide +kernel) t233 t234

theorem t231 : ok 30 9 529889086891 8 = true :=
  ok_out 29 9 529889086891 7 (by decide) (by decide +kernel) t232

theorem t229 : ok 31 8 529889086891 8 = true :=
  ok_in 30 8 529889086891 7 250565183787 (by decide) (by decide) (by decide +kernel) t230 t231

theorem t227 : ok 32 7 529889086891 8 = true :=
  ok_in 31 7 529889086891 7 529813048489 (by decide) (by decide) (by decide +kernel) t228 t229

theorem t226 : ok 33 6 529889086891 8 = true :=
  ok_out 32 6 529889086891 7 (by decide) (by decide +kernel) t227

theorem t240 : ok 30 9 197914220874 7 = true := by decide +kernel

theorem t243 : ok 28 11 477237580874 7 = true := by decide +kernel

theorem t245 : ok 27 12 472934730056 7 = true := by decide +kernel

theorem t246 : ok 27 12 477238123850 8 = true := by decide +kernel

theorem t244 : ok 28 11 477238123850 8 = true :=
  ok_in 27 11 477238123850 7 472934730056 (by decide) (by decide) (by decide +kernel) t245 t246

theorem t242 : ok 29 10 477238123850 8 = true :=
  ok_in 28 10 477238123850 7 477237580874 (by decide) (by decide) (by decide +kernel) t243 t244

theorem t241 : ok 30 9 477238123850 8 = true :=
  ok_out 29 9 477238123850 7 (by decide) (by decide +kernel) t242

theorem t239 : ok 31 8 477238123850 8 = true :=
  ok_in 30 8 477238123850 7 197914220874 (by decide) (by decide) (by decide +kernel) t240 t241

theorem t238 : ok 32 7 477238123850 8 = true :=
  ok_out 31 7 477238123850 7 (by decide) (by decide +kernel) t239

theorem t251 : ok 28 11 478269379752 7 = true := by decide +kernel

theorem t252 : ok 28 11 546993052841 8 = true := by decide +kernel

theorem t250 : ok 29 10 546993052841 8 = true :=
  ok_in 28 10 546993052841 7 478269379752 (by decide) (by decide) (by decide +kernel) t251 t252

theorem t249 : ok 30 9 546993052841 8 = true :=
  ok_out 29 9 546993052841 7 (by decide) (by decide +kernel) t250

theorem t248 : ok 31 8 546993052841 8 = true :=
  ok_out 30 8 546993052841 7 (by decide) (by decide +kernel) t249

theorem t254 : ok 30 9 267745188203 8 = true := by decide +kernel

theorem t257 : ok 28 11 478344877290 8 = true := by decide +kernel

theorem t259 : ok 27 12 542732143081 8 = true := by decide +kernel

theorem t261 : ok 26 13 263517296075 8 = true := by decide +kernel

theorem t264 : ok 24 15 545726912875 8 = true := by decide +kernel

theorem t265 : ok 24 15 547069091307 9 = true := by decide +kernel

theorem t263 : ok 25 14 547069091307 9 = true :=
  ok_in 24 14 547069091307 8 545726912875 (by decide) (by decide) (by decide +kernel) t264 t265

theorem t262 : ok 26 13 547069091307 9 = true :=
  ok_out 25 13 547069091307 8 (by decide) (by decide +kernel) t263

theorem t260 : ok 27 12 547069091307 9 = true :=
  ok_in 26 12 547069091307 8 263517296075 (by decide) (by decide) (by decide +kernel) t261 t262

theorem t258 : ok 28 11 547069091307 9 = true :=
  ok_in 27 11 547069091307 8 542732143081 (by decide) (by decide) (by decide +kernel) t259 t260

theorem t256 : ok 29 10 547069091307 9 = true :=
  ok_in 28 10 547069091307 8 478344877290 (by decide) (by decide) (by decide +kernel) t257 t258

theorem t255 : ok 30 9 547069091307 9 = true :=
  ok_out 29 9 547069091307 8 (by decide) (by decide +kernel) t256

theorem t253 : ok 31 8 547069091307 9 = true :=
  ok_in 30 8 547069091307 8 267745188203 (by decide) (by decide) (by decide +kernel) t254 t255

theorem t247 : ok 32 7 547069091307 9 = true :=
  ok_in 31 7 547069091307 8 546993052841 (by decide) (by decide) (by decide +kernel) t248 t253

theorem t237 : ok 33 6 547069091307 9 = true :=
  ok_in 32 6 547069091307 8 477238123850 (by decide) (by decide) (by decide +kernel) t238 t247

theorem t225 : ok 34 5 547069091307 9 = true :=
  ok_in 33 5 547069091307 8 529889086891 (by decide) (by decide) (by decide +kernel) t226 t237

theorem t224 : ok 35 4 547069091307 9 = true :=
  ok_out 34 4 547069091307 8 (by decide) (by decide +kernel) t225

theorem t271 : ok 30 9 200600131922 7 = true := by decide +kernel

theorem t273 : ok 29 10 54452721238 7 = true := by decide +kernel

theorem t275 : ok 28 11 198066804310 7 = true := by decide +kernel

theorem t276 : ok 28 11 200751161174 8 = true := by decide +kernel

theorem t274 : ok 29 10 200751161174 8 = true :=
  ok_in 28 10 200751161174 7 198066804310 (by decide) (by decide) (by decide +kernel) t275 t276

theorem t272 : ok 30 9 200751161174 8 = true :=
  ok_in 29 9 200751161174 7 54452721238 (by decide) (by decide) (by decide +kernel) t273 t274

theorem t270 : ok 31 8 200751161174 8 = true :=
  ok_in 30 8 200751161174 7 200600131922 (by decide) (by decide) (by decide +kernel) t271 t272

theorem t269 : ok 32 7 200751161174 8 = true :=
  ok_out 31 7 200751161174 7 (by decide) (by decide +kernel) t270

theorem t280 : ok 29 10 53307946644 7 = true := by decide +kernel

theorem t282 : ok 28 11 199065319060 7 = true := by decide +kernel

theorem t284 : ok 27 12 199606347924 7 = true := by decide +kernel

theorem t286 : ok 26 13 190999598736 7 = true := by decide +kernel

theorem t287 : ok 26 13 199606386324 8 = true := by decide +kernel

theorem t285 : ok 27 12 199606386324 8 = true :=
  ok_in 26 12 199606386324 7 190999598736 (by decide) (by decide) (by decide +kernel) t286 t287

theorem t283 : ok 28 11 199606386324 8 = true :=
  ok_in 27 11 199606386324 7 199606347924 (by decide) (by decide) (by decide +kernel) t284 t285

theorem t281 : ok 29 10 199606386324 8 = true :=
  ok_in 28 10 199606386324 7 199065319060 (by decide) (by decide) (by decide +kernel) t282 t283

theorem t279 : ok 30 9 199606386324 8 = true :=
  ok_in 29 9 199606386324 7 53307946644 (by decide) (by decide) (by decide +kernel) t280 t281

theorem t278 : ok 31 8 199606386324 8 = true :=
  ok_out 30 8 199606386324 7 (by decide) (by decide +kernel) t279

theorem t292 : ok 27 12 201669945680 7 = true := by decide +kernel

theorem t293 : ok 27 12 201678338386 8 = true := by decide +kernel

theorem t291 : ok 28 11 201678338386 8 = true :=
  ok_in 27 11 201678338386 7 201669945680 (by decide) (by decide) (by decide +kernel) t292 t293

theorem t290 : ok 29 10 201678338386 8 = true :=
  ok_out 28 10 201678338386 7 (by decide) (by decide +kernel) t291

theorem t289 : ok 30 9 201678338386 8 = true :=
  ok_out 29 9 201678338386 7 (by decide) (by decide +kernel) t290

theorem t296 : ok 28 11 52842378966 7 = true := by decide +kernel

theorem t297 : ok 28 11 55530927830 8 = true := by decide +kernel

theorem t295 : ok 29 10 55530927830 8 = true :=
  ok_in 28 10 55530927830 7 52842378966 (by decide) (by decide) (by decide +kernel) t296 t297

theorem t299 : ok 28 11 199140816598 8 = true := by decide +kernel

theorem t301 : ok 27 12 201820940756 8 = true := by decide +kernel

theorem t303 : ok 26 13 193155471314 8 = true := by decide +kernel

theorem t305 : ok 25 14 47075143574 8 = true := by decide +kernel

theorem t306 : ok 25 14 201829367766 9 = true := by decide +kernel

theorem t304 : ok 26 13 201829367766 9 = true :=
  ok_in 25 13 201829367766 8 47075143574 (by decide) (by decide) (by decide +kernel) t305 t306

theorem t302 : ok 27 12 201829367766 9 = true :=
  ok_in 26 12 201829367766 8 193155471314 (by decide) (by decide) (by decide +kernel) t303 t304

theorem t300 : ok 28 11 201829367766 9 = true :=
  ok_in 27 11 201829367766 8 201820940756 (by decide) (by decide) (by decide +kernel) t301 t302

theorem t298 : ok 29 10 201829367766 9 = true :=
  ok_in 28 10 201829367766 8 199140816598 (by decide) (by decide) (by decide +kernel) t299 t300

theorem t294 : ok 30 9 201829367766 9 = true :=
  ok_in 29 9 201829367766 8 55530927830 (by decide) (by decide) (by decide +kernel) t295 t298

theorem t288 : ok 31 8 201829367766 9 = true :=
  ok_in 30 8 201829367766 8 201678338386 (by decide) (by decide) (by decide +kernel) t289 t294

theorem t277 : ok 32 7 201829367766 9 = true :=
  ok_in 31 7 201829367766 8 199606386324 (by decide) (by decide) (by decide +kernel) t278 t288

theorem t268 : ok 33 6 201829367766 9 = true :=
  ok_in 32 6 201829367766 8 200751161174 (by decide) (by decide) (by decide +kernel) t269 t277

theorem t267 : ok 34 5 201829367766 9 = true :=
  ok_out 33 5 201829367766 8 (by decide) (by decide +kernel) t268

theorem t313 : ok 28 11 461089645740 7 = true := by decide +kernel

theorem t314 : ok 28 11 529813318829 8 = true := by decide +kernel

theorem t312 : ok 29 10 529813318829 8 = true :=
  ok_in 28 10 529813318829 7 461089645740 (by decide) (by decide) (by decide +kernel) t313 t314

theorem t311 : ok 30 9 529813318829 8 = true :=
  ok_out 29 9 529813318829 7 (by decide) (by decide +kernel) t312

theorem t310 : ok 31 8 529813318829 8 = true :=
  ok_out 30 8 529813318829 7 (by decide) (by decide +kernel) t311

theorem t319 : ok 27 12 252670994729 7 = true := by decide +kernel

theorem t320 : ok 27 12 252712937771 8 = true := by decide +kernel

theorem t318 : ok 28 11 252712937771 8 = true :=
  ok_in 27 11 252712937771 7 252670994729 (by decide) (by decide) (by decide +kernel) t319 t320

theorem t317 : ok 29 10 252712937771 8 = true :=
  ok_out 28 10 252712937771 7 (by decide) (by decide +kernel) t318

theorem t316 : ok 30 9 252712937771 8 = true :=
  ok_out 29 9 252712937771 7 (by decide) (by decide +kernel) t317

theorem t323 : ok 28 11 461165143214 8 = true := by decide +kernel

theorem t325 : ok 27 12 527699896749 8 = true := by decide +kernel

theorem t328 : ok 25 14 394462604711 8 = true := by decide +kernel

theorem t330 : ok 24 15 530694392111 8 = true := by decide +kernel

theorem t331 : ok 24 15 532036840879 9 = true := by decide +kernel

theorem t329 : ok 25 14 532036840879 9 = true :=
  ok_in 24 14 532036840879 8 530694392111 (by decide) (by decide) (by decide +kernel) t330 t331

theorem t327 : ok 26 13 532036840879 9 = true :=
  ok_in 25 13 532036840879 8 394462604711 (by decide) (by decide) (by decide +kernel) t328 t329

theorem t326 : ok 27 12 532036840879 9 = true :=
  ok_out 26 12 532036840879 8 (by decide) (by decide +kernel) t327

theorem t324 : ok 28 11 532036840879 9 = true :=
  ok_in 27 11 532036840879 8 527699896749 (by decide) (by decide) (by decide +kernel) t325 t326

theorem t322 : ok 29 10 532036840879 9 = true :=
  ok_in 28 10 532036840879 8 461165143214 (by decide) (by decide) (by decide +kernel) t323 t324

theorem t321 : ok 30 9 532036840879 9 = true :=
  ok_out 29 9 532036840879 8 (by decide) (by decide +kernel) t322

theorem t315 : ok 31 8 532036840879 9 = true :=
  ok_in 30 8 532036840879 8 252712937771 (by decide) (by decide) (by decide +kernel) t316 t321

theorem t309 : ok 32 7 532036840879 9 = true :=
  ok_in 31 7 532036840879 8 529813318829 (by decide) (by decide) (by decide +kernel) t310 t315

theorem t308 : ok 33 6 532036840879 9 = true :=
  ok_out 32 6 532036840879 8 (by decide) (by decide +kernel) t309

theorem t338 : ok 27 12 200592279896 7 = true := by decide +kernel

theorem t339 : ok 27 12 200600672602 8 = true := by decide +kernel

theorem t337 : ok 28 11 200600672602 8 = true :=
  ok_in 27 11 200600672602 7 200592279896 (by decide) (by decide) (by decide +kernel) t338 t339

theorem t336 : ok 29 10 200600672602 8 = true :=
  ok_out 28 10 200600672602 7 (by decide) (by decide +kernel) t337

theorem t335 : ok 30 9 200600672602 8 = true :=
  ok_out 29 9 200600672602 7 (by decide) (by decide +kernel) t336

theorem t342 : ok 28 11 330941240918 7 = true := by decide +kernel

theorem t343 : ok 28 11 333626136150 8 = true := by decide +kernel

theorem t341 : ok 29 10 333626136150 8 = true :=
  ok_in 28 10 333626136150 7 330941240918 (by decide) (by decide) (by decide +kernel) t342 t343

theorem t345 : ok 28 11 477239678558 8 = true := by decide +kernel

theorem t347 : ok 27 12 475621181788 8 = true := by decide +kernel

theorem t349 : ok 26 13 196372780890 8 = true := by decide +kernel

theorem t352 : ok 24 15 479654042446 8 = true := by decide +kernel

theorem t353 : ok 24 15 479924576094 9 = true := by decide +kernel

theorem t351 : ok 25 14 479924576094 9 = true :=
  ok_in 24 14 479924576094 8 479654042446 (by decide) (by decide) (by decide +kernel) t352 t353

theorem t350 : ok 26 13 479924576094 9 = true :=
  ok_out 25 13 479924576094 8 (by decide) (by decide +kernel) t351

theorem t348 : ok 27 12 479924576094 9 = true :=
  ok_in 26 12 479924576094 8 196372780890 (by decide) (by decide) (by decide +kernel) t349 t350

theorem t346 : ok 28 11 479924576094 9 = true :=
  ok_in 27 11 479924576094 8 475621181788 (by decide) (by decide) (by decide +kernel) t347 t348

theorem t344 : ok 29 10 479924576094 9 = true :=
  ok_in 28 10 479924576094 8 477239678558 (by decide) (by decide) (by decide +kernel) t345 t346

theorem t340 : ok 30 9 479924576094 9 = true :=
  ok_in 29 9 479924576094 8 333626136150 (by decide) (by decide) (by decide +kernel) t341 t344

theorem t334 : ok 31 8 479924576094 9 = true :=
  ok_in 30 8 479924576094 8 200600672602 (by decide) (by decide) (by decide +kernel) t335 t340

theorem t333 : ok 32 7 479924576094 9 = true :=
  ok_out 31 7 479924576094 8 (by decide) (by decide +kernel) t334

theorem t358 : ok 28 11 331973310100 7 = true := by decide +kernel

theorem t359 : ok 28 11 401233852053 8 = true := by decide +kernel

theorem t357 : ok 29 10 401233852053 8 = true :=
  ok_in 28 10 401233852053 7 331973310100 (by decide) (by decide) (by decide +kernel) t358 t359

theorem t361 : ok 28 11 478271747772 8 = true := by decide +kernel

theorem t363 : ok 27 12 543203731645 8 = true := by decide +kernel

theorem t365 : ok 26 13 264047597209 8 = true := by decide +kernel

theorem t366 : ok 26 13 547532291773 9 = true := by decide +kernel

theorem t364 : ok 27 12 547532291773 9 = true :=
  ok_in 26 12 547532291773 8 264047597209 (by decide) (by decide) (by decide +kernel) t365 t366

theorem t362 : ok 28 11 547532291773 9 = true :=
  ok_in 27 11 547532291773 8 543203731645 (by decide) (by decide) (by decide +kernel) t363 t364

theorem t360 : ok 29 10 547532291773 9 = true :=
  ok_in 28 10 547532291773 8 478271747772 (by decide) (by decide) (by decide +kernel) t361 t362

theorem t356 : ok 30 9 547532291773 9 = true :=
  ok_in 29 9 547532291773 8 401233852053 (by decide) (by decide) (by decide +kernel) t357 t360

theorem t355 : ok 31 8 547532291773 9 = true :=
  ok_out 30 8 547532291773 8 (by decide) (by decide +kernel) t356

theorem t371 : ok 27 12 270389963129 8 = true := by decide +kernel

theorem t373 : ok 26 13 261774791003 8 = true := by decide +kernel

theorem t375 : ok 25 14 115811887411 8 = true := by decide +kernel

theorem t376 : ok 25 14 270431910267 9 = true := by decide +kernel

theorem t374 : ok 26 13 270431910267 9 = true :=
  ok_in 25 13 270431910267 8 115811887411 (by decide) (by decide) (by decide +kernel) t375 t376

theorem t372 : ok 27 12 270431910267 9 = true :=
  ok_in 26 12 270431910267 8 261774791003 (by decide) (by decide) (by decide +kernel) t373 t374

theorem t370 : ok 28 11 270431910267 9 = true :=
  ok_in 27 11 270431910267 8 270389963129 (by decide) (by decide) (by decide +kernel) t371 t372

theorem t369 : ok 29 10 270431910267 9 = true :=
  ok_out 28 10 270431910267 8 (by decide) (by decide +kernel) t370

theorem t368 : ok 30 9 270431910267 9 = true :=
  ok_out 29 9 270431910267 8 (by decide) (by decide +kernel) t369

theorem t379 : ok 28 11 332048807638 8 = true := by decide +kernel

theorem t382 : ok 26 13 128495572691 8 = true := by decide +kernel

theorem t384 : ok 25 14 386143135383 8 = true := by decide +kernel

theorem t386 : ok 24 15 402381263431 8 = true := by decide +kernel

theorem t387 : ok 24 15 403457373911 9 = true := by decide +kernel

theorem t385 : ok 25 14 403457373911 9 = true :=
  ok_in 24 14 403457373911 8 402381263431 (by decide) (by decide) (by decide +kernel) t386 t387

theorem t383 : ok 26 13 403457373911 9 = true :=
  ok_in 25 13 403457373911 8 386143135383 (by decide) (by decide) (by decide +kernel) t384 t385

theorem t381 : ok 27 12 403457373911 9 = true :=
  ok_in 26 12 403457373911 8 128495572691 (by decide) (by decide) (by decide +kernel) t382 t383

theorem t380 : ok 28 11 403457373911 9 = true :=
  ok_out 27 11 403457373911 8 (by decide) (by decide +kernel) t381

theorem t378 : ok 29 10 403457373911 9 = true :=
  ok_in 28 10 403457373911 8 332048807638 (by decide) (by decide) (by decide +kernel) t379 t380

theorem t391 : ok 26 13 194795443930 8 = true := by decide +kernel

theorem t393 : ok 25 14 323593021110 8 = true := by decide +kernel

theorem t394 : ok 25 14 478347245310 9 = true := by decide +kernel

theorem t392 : ok 26 13 478347245310 9 = true :=
  ok_in 25 13 478347245310 8 323593021110 (by decide) (by decide) (by decide +kernel) t393 t394

theorem t390 : ok 27 12 478347245310 9 = true :=
  ok_in 26 12 478347245310 8 194795443930 (by decide) (by decide) (by decide +kernel) t391 t392

theorem t389 : ok 28 11 478347245310 9 = true :=
  ok_out 27 11 478347245310 8 (by decide) (by decide +kernel) t390

theorem t398 : ok 25 14 390664628661 8 = true := by decide +kernel

theorem t399 : ok 25 14 545418865149 9 = true := by decide +kernel

theorem t397 : ok 26 13 545418865149 9 = true :=
  ok_in 25 13 545418865149 8 390664628661 (by decide) (by decide) (by decide +kernel) t398 t399

theorem t396 : ok 27 12 545418865149 9 = true :=
  ok_out 26 12 545418865149 8 (by decide) (by decide +kernel) t397

theorem t403 : ok 24 15 264859472715 8 = true := by decide +kernel

theorem t404 : ok 24 15 266204010459 9 = true := by decide +kernel

theorem t402 : ok 25 14 266204010459 9 = true :=
  ok_in 24 14 266204010459 8 264859472715 (by decide) (by decide) (by decide +kernel) t403 t404

theorem t401 : ok 26 13 266204010459 9 = true :=
  ok_out 25 13 266204010459 8 (by decide) (by decide +kernel) t402

theorem t406 : ok 25 14 395001573303 9 = true := by decide +kernel

theorem t408 : ok 24 15 548411267951 9 = true := by decide +kernel

theorem t410 : ok 23 16 532304819966 9 = true := by decide +kernel

theorem t412 : ok 22 17 479421361661 9 = true := by decide +kernel

theorem t413 : ok 22 17 549755813887 10 = true := by decide +kernel

theorem t411 : ok 23 16 549755813887 10 = true :=
  ok_in 22 16 549755813887 9 479421361661 (by decide) (by decide) (by decide +kernel) t412 t413

theorem t409 : ok 24 15 549755813887 10 = true :=
  ok_in 23 15 549755813887 9 532304819966 (by decide) (by decide) (by decide +kernel) t410 t411

theorem t407 : ok 25 14 549755813887 10 = true :=
  ok_in 24 14 549755813887 9 548411267951 (by decide) (by decide) (by decide +kernel) t408 t409

theorem t405 : ok 26 13 549755813887 10 = true :=
  ok_in 25 13 549755813887 9 395001573303 (by decide) (by decide) (by decide +kernel) t406 t407

theorem t400 : ok 27 12 549755813887 10 = true :=
  ok_in 26 12 549755813887 9 266204010459 (by decide) (by decide) (by decide +kernel) t401 t405

theorem t395 : ok 28 11 549755813887 10 = true :=
  ok_in 27 11 549755813887 9 545418865149 (by decide) (by decide) (by decide +kernel) t396 t400

theorem t388 : ok 29 10 549755813887 10 = true :=
  ok_in 28 10 549755813887 9 478347245310 (by decide) (by decide) (by decide +kernel) t389 t395

theorem t377 : ok 30 9 549755813887 10 = true :=
  ok_in 29 9 549755813887 9 403457373911 (by decide) (by decide) (by decide +kernel) t378 t388

theorem t367 : ok 31 8 549755813887 10 = true :=
  ok_in 30 8 549755813887 9 270431910267 (by decide) (by decide) (by decide +kernel) t368 t377

theorem t354 : ok 32 7 549755813887 10 = true :=
  ok_in 31 7 549755813887 9 547532291773 (by decide) (by decide) (by decide +kernel) t355 t367

theorem t332 : ok 33 6 549755813887 10 = true :=
  ok_in 32 6 549755813887 9 479924576094 (by decide) (by decide) (by decide +kernel) t333 t354

theorem t307 : ok 34 5 549755813887 10 = true :=
  ok_in 33 5 549755813887 9 532036840879 (by decide) (by decide) (by decide +kernel) t308 t332

theorem t266 : ok 35 4 549755813887 10 = true :=
  ok_in 34 4 549755813887 9 201829367766 (by decide) (by decide) (by decide +kernel) t267 t307

theorem t223 : ok 36 3 549755813887 10 = true :=
  ok_in 35 3 549755813887 9 547069091307 (by decide) (by decide) (by decide +kernel) t224 t266

theorem t161 : ok 37 2 549755813887 10 = true :=
  ok_in 36 2 549755813887 9 410973499125 (by decide) (by decide) (by decide +kernel) t162 t223

theorem t79 : ok 38 1 549755813887 10 = true :=
  ok_in 37 1 549755813887 9 532424882042 (by decide) (by decide) (by decide +kernel) t80 t161

theorem t0 : ok 39 0 549755813887 10 = true :=
  ok_in 38 0 549755813887 9 541090347949 (by decide) (by decide) (by decide +kernel) t1 t79

theorem ok_main : ok 39 0 549755813887 10 = true := t0

theorem irr : ∀ i : Fin 39, (nb i.val).testBit i.val = false := by decide +kernel

theorem symm : ∀ i j : Fin 39, (nb i.val).testBit j.val = (nb j.val).testBit i.val := by
  decide +kernel

theorem tri : ∀ a b : Fin 39, (nb a.val).testBit b.val = true → nb a.val &&& nb b.val = 0 := by
  decide +kernel

end R310T

open Boundless.Problems.Curated.RamseyThreeTen in
theorem BR.solution : Lower := by
  refine ⟨fun i j => (R310T.nb i.val).testBit j.val = true, ?_, ?_, ?_, ?_⟩
  · intro i h
    rw [R310T.irr i] at h
    exact Bool.false_ne_true h
  · intro i j h
    rw [R310T.symm j i]
    exact h
  · intro a b c ⟨hab, hbc, hac⟩
    have h0 := R310T.tri a b hab
    have h1 : (R310T.nb a.val &&& R310T.nb b.val).testBit c.val = true := by
      rw [Nat.testBit_and, hac, hbc]
      rfl
    rw [h0, Nat.zero_testBit] at h1
    exact Bool.false_ne_true h1
  · intro f hf
    apply Classical.byContradiction
    intro hne
    have hp : ∀ i j, (R310T.nb (f i).val).testBit (f j).val = false := by
      intro i j
      cases h : (R310T.nb (f i).val).testBit (f j).val with
      | false => rfl
      | true => exact absurd ⟨i, j, h⟩ hne
    have hfalse := R310T.ok_false 39 0 549755813887 10
      ((List.finRange 10).map (fun i => (f i).val))
      ((List.nodup_finRange 10).map (fun i => (f i).val)
        (fun a b hab h => hab (hf (Fin.ext h))))
      (by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        have h39 := (f i).isLt
        exact ⟨Nat.zero_le _, by omega, h39, R310T.M_bit _ h39⟩)
      (by
        intro x hx y hy
        rw [List.mem_map] at hx hy
        obtain ⟨i, _, rfl⟩ := hx
        obtain ⟨j, _, rfl⟩ := hy
        exact hp i j)
      (by simp)
    rw [R310T.ok_main] at hfalse
    exact Bool.noConfusion hfalse
