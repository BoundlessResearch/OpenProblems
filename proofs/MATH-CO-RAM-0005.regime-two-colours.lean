import Boundless.Problems.Curated.HindmanSumsProducts

namespace HindmanSumsProductsProof

open Boundless.Problems.Curated.HindmanSumsProducts

private def Avoids (f : ℕ → Bool) : Prop :=
  ∀ x y : ℕ, 0 < x → x < y →
    ¬ (f y = f x ∧ f (x + y) = f x ∧ f (x * y) = f x)

private lemma clash_pat {f : ℕ → Bool} (h : Avoids f) (x y : ℕ) (b : Bool)
    (hx : 0 < x) (hxy : x < y)
    (h1 : f x = b) (h2 : f y = b) (h3 : f (x + y) = b) (h4 : f (x * y) = b) : False :=
  h x y hx hxy ⟨h2.trans h1.symm, h3.trans h1.symm, h4.trans h1.symm⟩

private lemma force_ne {f : ℕ → Bool} {n : ℕ} {b : Bool}
    (hc : f n = b → False) : f n = !b := by
  cases hn : f n <;> cases b <;> simp_all

private lemma avoids_false {f : ℕ → Bool} (h : Avoids f) (h1 : f 1 = true) : False := by
  cases h3 : f 3
  ·
    cases h5 : f 5
    ·
      cases h8 : f 8
      ·
        have h15 : f 15 = true := force_ne fun ht =>
          clash_pat h 3 5 false (by decide) (by decide) h3 h5 h8 ht
        have h14 : f 14 = false := force_ne fun ht =>
          clash_pat h 1 14 true (by decide) (by decide) h1 ht h15 ht
        have h16 : f 16 = false := force_ne fun ht =>
          clash_pat h 1 15 true (by decide) (by decide) h1 h15 ht h15
        cases h11 : f 11
        ·
          have h24 : f 24 = true := force_ne fun ht =>
            clash_pat h 3 8 false (by decide) (by decide) h3 h8 h11 ht
          have h33 : f 33 = true := force_ne fun ht =>
            clash_pat h 3 11 false (by decide) (by decide) h3 h11 h14 ht
          have h55 : f 55 = true := force_ne fun ht =>
            clash_pat h 5 11 false (by decide) (by decide) h5 h11 h16 ht
          have h23 : f 23 = false := force_ne fun ht =>
            clash_pat h 1 23 true (by decide) (by decide) h1 ht h24 ht
          have h25 : f 25 = false := force_ne fun ht =>
            clash_pat h 1 24 true (by decide) (by decide) h1 h24 ht h24
          have h32 : f 32 = false := force_ne fun ht =>
            clash_pat h 1 32 true (by decide) (by decide) h1 ht h33 ht
          have h54 : f 54 = false := force_ne fun ht =>
            clash_pat h 1 54 true (by decide) (by decide) h1 ht h55 ht
          have h154 : f 154 = true := force_ne fun ht =>
            clash_pat h 11 14 false (by decide) (by decide) h11 h14 h25 ht
          have h153 : f 153 = false := force_ne fun ht =>
            clash_pat h 1 153 true (by decide) (by decide) h1 ht h154 ht
          have h155 : f 155 = false := force_ne fun ht =>
            clash_pat h 1 154 true (by decide) (by decide) h1 h154 ht h154
          have h51 : f 51 = true := force_ne fun ht =>
            clash_pat h 3 51 false (by decide) (by decide) h3 ht h54 h153
          have h52 : f 52 = false := force_ne fun ht =>
            clash_pat h 1 51 true (by decide) (by decide) h1 h51 ht h51
          cases h6 : f 6
          ·
            have h2 : f 2 = true := force_ne fun ht =>
              clash_pat h 2 3 false (by decide) (by decide) ht h3 h5 h6
            have h30 : f 30 = true := force_ne fun ht =>
              clash_pat h 5 6 false (by decide) (by decide) h5 h6 h11 ht
            have h48 : f 48 = true := force_ne fun ht =>
              clash_pat h 6 8 false (by decide) (by decide) h6 h8 h14 ht
            have h29 : f 29 = false := force_ne fun ht =>
              clash_pat h 1 29 true (by decide) (by decide) h1 ht h30 ht
            have h31 : f 31 = false := force_ne fun ht =>
              clash_pat h 1 30 true (by decide) (by decide) h1 h30 ht h30
            have h49 : f 49 = false := force_ne fun ht =>
              clash_pat h 1 48 true (by decide) (by decide) h1 h48 ht h48
            have h17 : f 17 = false := force_ne fun ht =>
              clash_pat h 2 15 true (by decide) (by decide) h2 h15 ht h30
            have h26 : f 26 = false := force_ne fun ht =>
              clash_pat h 2 24 true (by decide) (by decide) h2 h24 ht h48
            have h42 : f 42 = true := force_ne fun ht =>
              clash_pat h 3 14 false (by decide) (by decide) h3 h14 h17 ht
            have h69 : f 69 = true := force_ne fun ht =>
              clash_pat h 3 23 false (by decide) (by decide) h3 h23 h26 ht
            have h147 : f 147 = true := force_ne fun ht =>
              clash_pat h 3 49 false (by decide) (by decide) h3 h49 h52 ht
            have h36 : f 36 = true := force_ne fun ht =>
              clash_pat h 5 31 false (by decide) (by decide) h5 h31 ht h155
            have h138 : f 138 = true := force_ne fun ht =>
              clash_pat h 6 23 false (by decide) (by decide) h6 h23 h29 ht
            have h37 : f 37 = false := force_ne fun ht =>
              clash_pat h 1 36 true (by decide) (by decide) h1 h36 ht h36
            have h41 : f 41 = false := force_ne fun ht =>
              clash_pat h 1 41 true (by decide) (by decide) h1 ht h42 ht
            have h68 : f 68 = false := force_ne fun ht =>
              clash_pat h 1 68 true (by decide) (by decide) h1 ht h69 ht
            have h148 : f 148 = false := force_ne fun ht =>
              clash_pat h 1 147 true (by decide) (by decide) h1 h147 ht h147
            have h71 : f 71 = false := force_ne fun ht =>
              clash_pat h 2 69 true (by decide) (by decide) h2 h69 ht h138
            have h204 : f 204 = true := force_ne fun ht =>
              clash_pat h 3 68 false (by decide) (by decide) h3 h68 h71 ht
            have h4 : f 4 = true := force_ne fun ht =>
              clash_pat h 4 37 false (by decide) (by decide) ht h37 h41 h148
            exact clash_pat h 4 51 true (by decide) (by decide) h4 h51 h55 h204
          ·
            have h7 : f 7 = false := force_ne fun ht =>
              clash_pat h 1 6 true (by decide) (by decide) h1 h6 ht h6
            have h175 : f 175 = true := force_ne fun ht =>
              clash_pat h 7 25 false (by decide) (by decide) h7 h25 h32 ht
            have h176 : f 176 = false := force_ne fun ht =>
              clash_pat h 1 175 true (by decide) (by decide) h1 h175 ht h175
            have h27 : f 27 = true := force_ne fun ht =>
              clash_pat h 11 16 false (by decide) (by decide) h11 h16 ht h176
            have h26 : f 26 = false := force_ne fun ht =>
              clash_pat h 1 26 true (by decide) (by decide) h1 ht h27 ht
            have h28 : f 28 = false := force_ne fun ht =>
              clash_pat h 1 27 true (by decide) (by decide) h1 h27 ht h27
            have h69 : f 69 = true := force_ne fun ht =>
              clash_pat h 3 23 false (by decide) (by decide) h3 h23 h26 ht
            have h4 : f 4 = true := force_ne fun ht =>
              clash_pat h 4 7 false (by decide) (by decide) ht h7 h11 h28
            have h70 : f 70 = false := force_ne fun ht =>
              clash_pat h 1 69 true (by decide) (by decide) h1 h69 ht h69
            have h19 : f 19 = true := force_ne fun ht =>
              clash_pat h 5 14 false (by decide) (by decide) h5 h14 ht h70
            have h20 : f 20 = false := force_ne fun ht =>
              clash_pat h 1 19 true (by decide) (by decide) h1 h19 ht h19
            have h60 : f 60 = true := force_ne fun ht =>
              clash_pat h 3 20 false (by decide) (by decide) h3 h20 h23 ht
            exact clash_pat h 4 15 true (by decide) (by decide) h4 h15 h19 h60
        ·
          have h10 : f 10 = false := force_ne fun ht =>
            clash_pat h 1 10 true (by decide) (by decide) h1 ht h11 ht
          have h12 : f 12 = false := force_ne fun ht =>
            clash_pat h 1 11 true (by decide) (by decide) h1 h11 ht h11
          have h2 : f 2 = true := force_ne fun ht =>
            clash_pat h 2 8 false (by decide) (by decide) ht h8 h10 h16
          cases h30 : f 30
          ·
            have h13 : f 13 = true := force_ne fun ht =>
              clash_pat h 3 10 false (by decide) (by decide) h3 h10 ht h30
            have h22 : f 22 = false := force_ne fun ht =>
              clash_pat h 2 11 true (by decide) (by decide) h2 h11 h13 ht
            have h26 : f 26 = false := force_ne fun ht =>
              clash_pat h 2 13 true (by decide) (by decide) h2 h13 h15 ht
            have h176 : f 176 = true := force_ne fun ht =>
              clash_pat h 8 22 false (by decide) (by decide) h8 h22 h30 ht
            have h120 : f 120 = true := force_ne fun ht =>
              clash_pat h 10 12 false (by decide) (by decide) h10 h12 h22 ht
            have h160 : f 160 = true := force_ne fun ht =>
              clash_pat h 10 16 false (by decide) (by decide) h10 h16 h26 ht
            have h161 : f 161 = false := force_ne fun ht =>
              clash_pat h 1 160 true (by decide) (by decide) h1 h160 ht h160
            have h177 : f 177 = false := force_ne fun ht =>
              clash_pat h 1 176 true (by decide) (by decide) h1 h176 ht h176
            cases h6 : f 6
            ·
              have h60 : f 60 = true := force_ne fun ht =>
                clash_pat h 6 10 false (by decide) (by decide) h6 h10 h16 ht
              have h59 : f 59 = false := force_ne fun ht =>
                clash_pat h 1 59 true (by decide) (by decide) h1 ht h60 ht
              have h62 : f 62 = false := force_ne fun ht =>
                clash_pat h 2 60 true (by decide) (by decide) h2 h60 ht h120
              exact clash_pat h 3 59 false (by decide) (by decide) h3 h59 h62 h177
            ·
              have h7 : f 7 = false := force_ne fun ht =>
                clash_pat h 1 6 true (by decide) (by decide) h1 h6 ht h6
              have h4 : f 4 = true := force_ne fun ht =>
                clash_pat h 3 4 false (by decide) (by decide) h3 ht h7 h12
              have h21 : f 21 = true := force_ne fun ht =>
                clash_pat h 3 7 false (by decide) (by decide) h3 h7 h10 ht
              have h44 : f 44 = false := force_ne fun ht =>
                clash_pat h 4 11 true (by decide) (by decide) h4 h11 h15 ht
              have h35 : f 35 = true := force_ne fun ht =>
                clash_pat h 5 7 false (by decide) (by decide) h5 h7 h12 ht
              have h23 : f 23 = true := force_ne fun ht =>
                clash_pat h 7 23 false (by decide) (by decide) h7 ht h30 h161
              have h24 : f 24 = false := force_ne fun ht =>
                clash_pat h 1 23 true (by decide) (by decide) h1 h23 ht h23
              have h36 : f 36 = false := force_ne fun ht =>
                clash_pat h 1 35 true (by decide) (by decide) h1 h35 ht h35
              have h42 : f 42 = false := force_ne fun ht =>
                clash_pat h 2 21 true (by decide) (by decide) h2 h21 h23 ht
              have h17 : f 17 = true := force_ne fun ht =>
                clash_pat h 3 14 false (by decide) (by decide) h3 h14 ht h42
              have h66 : f 66 = false := force_ne fun ht =>
                clash_pat h 6 11 true (by decide) (by decide) h6 h11 h17 ht
              have h140 : f 140 = true := force_ne fun ht =>
                clash_pat h 10 14 false (by decide) (by decide) h10 h14 h24 ht
              have h18 : f 18 = false := force_ne fun ht =>
                clash_pat h 1 17 true (by decide) (by decide) h1 h17 ht h17
              have h25 : f 25 = true := force_ne fun ht =>
                clash_pat h 3 22 false (by decide) (by decide) h3 h22 ht h66
              have h84 : f 84 = false := force_ne fun ht =>
                clash_pat h 4 21 true (by decide) (by decide) h4 h21 h25 ht
              have h39 : f 39 = false := force_ne fun ht =>
                clash_pat h 4 35 true (by decide) (by decide) h4 h35 ht h140
              have h195 : f 195 = true := force_ne fun ht =>
                clash_pat h 5 39 false (by decide) (by decide) h5 h39 h44 ht
              have h80 : f 80 = true := force_ne fun ht =>
                clash_pat h 8 10 false (by decide) (by decide) h8 h10 h18 ht
              have h28 : f 28 = false := force_ne fun ht =>
                clash_pat h 13 15 true (by decide) (by decide) h13 h15 ht h195
              have h81 : f 81 = false := force_ne fun ht =>
                clash_pat h 1 80 true (by decide) (by decide) h1 h80 ht h80
              have h27 : f 27 = true := force_ne fun ht =>
                clash_pat h 3 27 false (by decide) (by decide) h3 ht h30 h81
              have h31 : f 31 = true := force_ne fun ht =>
                clash_pat h 3 28 false (by decide) (by decide) h3 h28 ht h84
              have h108 : f 108 = true := force_ne fun ht =>
                clash_pat h 3 36 false (by decide) (by decide) h3 h36 h39 ht
              exact clash_pat h 4 27 true (by decide) (by decide) h4 h27 h31 h108
          ·
            have h29 : f 29 = false := force_ne fun ht =>
              clash_pat h 1 29 true (by decide) (by decide) h1 ht h30 ht
            have h17 : f 17 = false := force_ne fun ht =>
              clash_pat h 2 15 true (by decide) (by decide) h2 h15 ht h30
            have h42 : f 42 = true := force_ne fun ht =>
              clash_pat h 3 14 false (by decide) (by decide) h3 h14 h17 ht
            have h60 : f 60 = true := force_ne fun ht =>
              clash_pat h 5 12 false (by decide) (by decide) h5 h12 h17 ht
            have h204 : f 204 = true := force_ne fun ht =>
              clash_pat h 12 17 false (by decide) (by decide) h12 h17 h29 ht
            have h41 : f 41 = false := force_ne fun ht =>
              clash_pat h 1 41 true (by decide) (by decide) h1 ht h42 ht
            have h205 : f 205 = false := force_ne fun ht =>
              clash_pat h 1 204 true (by decide) (by decide) h1 h204 ht h204
            have h32 : f 32 = false := force_ne fun ht =>
              clash_pat h 2 30 true (by decide) (by decide) h2 h30 ht h60
            have h4 : f 4 = true := force_ne fun ht =>
              clash_pat h 4 8 false (by decide) (by decide) ht h8 h12 h32
            have h46 : f 46 = true := force_ne fun ht =>
              clash_pat h 5 41 false (by decide) (by decide) h5 h41 ht h205
            have h168 : f 168 = false := force_ne fun ht =>
              clash_pat h 4 42 true (by decide) (by decide) h4 h42 h46 ht
            have h26 : f 26 = true := force_ne fun ht =>
              clash_pat h 12 14 false (by decide) (by decide) h12 h14 ht h168
            have h13 : f 13 = false := force_ne fun ht =>
              clash_pat h 2 13 true (by decide) (by decide) h2 ht h15 h26
            have h39 : f 39 = true := force_ne fun ht =>
              clash_pat h 3 13 false (by decide) (by decide) h3 h13 h16 ht
            have h40 : f 40 = true := force_ne fun ht =>
              clash_pat h 5 8 false (by decide) (by decide) h5 h8 h13 ht
            exact clash_pat h 1 39 true (by decide) (by decide) h1 h39 h40 h39
      ·
        have h7 : f 7 = false := force_ne fun ht =>
          clash_pat h 1 7 true (by decide) (by decide) h1 ht h8 ht
        have h9 : f 9 = false := force_ne fun ht =>
          clash_pat h 1 8 true (by decide) (by decide) h1 h8 ht h8
        cases h12 : f 12
        ·
          have h4 : f 4 = true := force_ne fun ht =>
            clash_pat h 3 4 false (by decide) (by decide) h3 ht h7 h12
          have h27 : f 27 = true := force_ne fun ht =>
            clash_pat h 3 9 false (by decide) (by decide) h3 h9 h12 ht
          have h35 : f 35 = true := force_ne fun ht =>
            clash_pat h 5 7 false (by decide) (by decide) h5 h7 h12 ht
          have h26 : f 26 = false := force_ne fun ht =>
            clash_pat h 1 26 true (by decide) (by decide) h1 ht h27 ht
          have h36 : f 36 = false := force_ne fun ht =>
            clash_pat h 1 35 true (by decide) (by decide) h1 h35 ht h35
          have h15 : f 15 = true := force_ne fun ht =>
            clash_pat h 3 12 false (by decide) (by decide) h3 h12 ht h36
          have h14 : f 14 = false := force_ne fun ht =>
            clash_pat h 1 14 true (by decide) (by decide) h1 ht h15 ht
          have h16 : f 16 = false := force_ne fun ht =>
            clash_pat h 1 15 true (by decide) (by decide) h1 h15 ht h15
          have h2 : f 2 = true := force_ne fun ht =>
            clash_pat h 2 7 false (by decide) (by decide) ht h7 h9 h14
          have h45 : f 45 = true := force_ne fun ht =>
            clash_pat h 5 9 false (by decide) (by decide) h5 h9 h14 ht
          have h44 : f 44 = false := force_ne fun ht =>
            clash_pat h 1 44 true (by decide) (by decide) h1 ht h45 ht
          have h6 : f 6 = false := force_ne fun ht =>
            clash_pat h 2 4 true (by decide) (by decide) h2 h4 ht h8
          have h18 : f 18 = true := force_ne fun ht =>
            clash_pat h 3 6 false (by decide) (by decide) h3 h6 h9 ht
          have h19 : f 19 = false := force_ne fun ht =>
            clash_pat h 1 18 true (by decide) (by decide) h1 h18 ht h18
          have h48 : f 48 = true := force_ne fun ht =>
            clash_pat h 3 16 false (by decide) (by decide) h3 h16 h19 ht
          have h133 : f 133 = true := force_ne fun ht =>
            clash_pat h 7 19 false (by decide) (by decide) h7 h19 h26 ht
          have h47 : f 47 = false := force_ne fun ht =>
            clash_pat h 1 47 true (by decide) (by decide) h1 ht h48 ht
          have h132 : f 132 = false := force_ne fun ht =>
            clash_pat h 1 132 true (by decide) (by decide) h1 ht h133 ht
          exact clash_pat h 3 44 false (by decide) (by decide) h3 h44 h47 h132
        ·
          have h11 : f 11 = false := force_ne fun ht =>
            clash_pat h 1 11 true (by decide) (by decide) h1 ht h12 ht
          have h13 : f 13 = false := force_ne fun ht =>
            clash_pat h 1 12 true (by decide) (by decide) h1 h12 ht h12
          cases h2 : f 2
          ·
            have h6 : f 6 = true := force_ne fun ht =>
              clash_pat h 2 3 false (by decide) (by decide) h2 h3 h5 ht
            have h10 : f 10 = true := force_ne fun ht =>
              clash_pat h 2 5 false (by decide) (by decide) h2 h5 h7 ht
            have h14 : f 14 = true := force_ne fun ht =>
              clash_pat h 2 7 false (by decide) (by decide) h2 h7 h9 ht
            have h18 : f 18 = true := force_ne fun ht =>
              clash_pat h 2 9 false (by decide) (by decide) h2 h9 h11 ht
            have h48 : f 48 = false := force_ne fun ht =>
              clash_pat h 6 8 true (by decide) (by decide) h6 h8 h14 ht
            have h72 : f 72 = false := force_ne fun ht =>
              clash_pat h 6 12 true (by decide) (by decide) h6 h12 h18 ht
            have h15 : f 15 = false := force_ne fun ht =>
              clash_pat h 1 14 true (by decide) (by decide) h1 h14 ht h14
            have h19 : f 19 = false := force_ne fun ht =>
              clash_pat h 1 18 true (by decide) (by decide) h1 h18 ht h18
            have h26 : f 26 = true := force_ne fun ht =>
              clash_pat h 2 13 false (by decide) (by decide) h2 h13 h15 ht
            have h16 : f 16 = true := force_ne fun ht =>
              clash_pat h 3 16 false (by decide) (by decide) h3 ht h19 h48
            have h60 : f 60 = false := force_ne fun ht =>
              clash_pat h 6 10 true (by decide) (by decide) h6 h10 h16 ht
            have h27 : f 27 = false := force_ne fun ht =>
              clash_pat h 1 26 true (by decide) (by decide) h1 h26 ht h26
            have h24 : f 24 = true := force_ne fun ht =>
              clash_pat h 3 24 false (by decide) (by decide) h3 ht h27 h72
            have h4 : f 4 = false := force_ne fun ht =>
              clash_pat h 4 6 true (by decide) (by decide) ht h6 h10 h24
            exact clash_pat h 4 15 false (by decide) (by decide) h4 h15 h19 h60
          ·
            have h6 : f 6 = false := force_ne fun ht =>
              clash_pat h 2 6 true (by decide) (by decide) h2 ht h8 h12
            have h18 : f 18 = true := force_ne fun ht =>
              clash_pat h 3 6 false (by decide) (by decide) h3 h6 h9 ht
            have h42 : f 42 = true := force_ne fun ht =>
              clash_pat h 6 7 false (by decide) (by decide) h6 h7 h13 ht
            have h19 : f 19 = false := force_ne fun ht =>
              clash_pat h 1 18 true (by decide) (by decide) h1 h18 ht h18
            have h41 : f 41 = false := force_ne fun ht =>
              clash_pat h 1 41 true (by decide) (by decide) h1 ht h42 ht
            have h43 : f 43 = false := force_ne fun ht =>
              clash_pat h 1 42 true (by decide) (by decide) h1 h42 ht h42
            cases h4 : f 4
            ·
              have h20 : f 20 = true := force_ne fun ht =>
                clash_pat h 4 5 false (by decide) (by decide) h4 h5 h9 ht
              have h36 : f 36 = true := force_ne fun ht =>
                clash_pat h 4 9 false (by decide) (by decide) h4 h9 h13 ht
              exact clash_pat h 2 18 true (by decide) (by decide) h2 h18 h20 h36
            ·
              have h32 : f 32 = false := force_ne fun ht =>
                clash_pat h 4 8 true (by decide) (by decide) h4 h8 h12 ht
              have h247 : f 247 = true := force_ne fun ht =>
                clash_pat h 13 19 false (by decide) (by decide) h13 h19 h32 ht
              have h246 : f 246 = false := force_ne fun ht =>
                clash_pat h 1 246 true (by decide) (by decide) h1 ht h247 ht
              have h47 : f 47 = true := force_ne fun ht =>
                clash_pat h 6 41 false (by decide) (by decide) h6 h41 ht h246
              have h46 : f 46 = false := force_ne fun ht =>
                clash_pat h 1 46 true (by decide) (by decide) h1 ht h47 ht
              have h48 : f 48 = false := force_ne fun ht =>
                clash_pat h 1 47 true (by decide) (by decide) h1 h47 ht h47
              have h16 : f 16 = true := force_ne fun ht =>
                clash_pat h 3 16 false (by decide) (by decide) h3 ht h19 h48
              have h129 : f 129 = true := force_ne fun ht =>
                clash_pat h 3 43 false (by decide) (by decide) h3 h43 h46 ht
              have h130 : f 130 = false := force_ne fun ht =>
                clash_pat h 1 129 true (by decide) (by decide) h1 h129 ht h129
              have h10 : f 10 = false := force_ne fun ht =>
                clash_pat h 2 8 true (by decide) (by decide) h2 h8 ht h16
              have h21 : f 21 = true := force_ne fun ht =>
                clash_pat h 3 7 false (by decide) (by decide) h3 h7 h10 ht
              have h23 : f 23 = true := force_ne fun ht =>
                clash_pat h 10 13 false (by decide) (by decide) h10 h13 ht h130
              exact clash_pat h 2 21 true (by decide) (by decide) h2 h21 h23 h42
    ·
      have h4 : f 4 = false := force_ne fun ht =>
        clash_pat h 1 4 true (by decide) (by decide) h1 ht h5 ht
      have h6 : f 6 = false := force_ne fun ht =>
        clash_pat h 1 5 true (by decide) (by decide) h1 h5 ht h5
      cases h7 : f 7
      ·
        have h12 : f 12 = true := force_ne fun ht =>
          clash_pat h 3 4 false (by decide) (by decide) h3 h4 h7 ht
        have h11 : f 11 = false := force_ne fun ht =>
          clash_pat h 1 11 true (by decide) (by decide) h1 ht h12 ht
        have h13 : f 13 = false := force_ne fun ht =>
          clash_pat h 1 12 true (by decide) (by decide) h1 h12 ht h12
        have h28 : f 28 = true := force_ne fun ht =>
          clash_pat h 4 7 false (by decide) (by decide) h4 h7 h11 ht
        have h42 : f 42 = true := force_ne fun ht =>
          clash_pat h 6 7 false (by decide) (by decide) h6 h7 h13 ht
        have h27 : f 27 = false := force_ne fun ht =>
          clash_pat h 1 27 true (by decide) (by decide) h1 ht h28 ht
        have h41 : f 41 = false := force_ne fun ht =>
          clash_pat h 1 41 true (by decide) (by decide) h1 ht h42 ht
        have h43 : f 43 = false := force_ne fun ht =>
          clash_pat h 1 42 true (by decide) (by decide) h1 h42 ht h42
        cases h8 : f 8
        ·
          have h2 : f 2 = true := force_ne fun ht =>
            clash_pat h 2 4 false (by decide) (by decide) ht h4 h6 h8
          have h24 : f 24 = true := force_ne fun ht =>
            clash_pat h 3 8 false (by decide) (by decide) h3 h8 h11 ht
          have h14 : f 14 = false := force_ne fun ht =>
            clash_pat h 2 12 true (by decide) (by decide) h2 h12 ht h24
          have h33 : f 33 = true := force_ne fun ht =>
            clash_pat h 3 11 false (by decide) (by decide) h3 h11 h14 ht
          have h140 : f 140 = false := force_ne fun ht =>
            clash_pat h 5 28 true (by decide) (by decide) h5 h28 h33 ht
          have h20 : f 20 = true := force_ne fun ht =>
            clash_pat h 7 20 false (by decide) (by decide) h7 ht h27 h140
          have h21 : f 21 = false := force_ne fun ht =>
            clash_pat h 1 20 true (by decide) (by decide) h1 h20 ht h20
          have h10 : f 10 = false := force_ne fun ht =>
            clash_pat h 2 10 true (by decide) (by decide) h2 ht h12 h20
          exact clash_pat h 3 7 false (by decide) (by decide) h3 h7 h10 h21
        ·
          have h9 : f 9 = false := force_ne fun ht =>
            clash_pat h 1 8 true (by decide) (by decide) h1 h8 ht h8
          have h18 : f 18 = true := force_ne fun ht =>
            clash_pat h 3 6 false (by decide) (by decide) h3 h6 h9 ht
          have h36 : f 36 = true := force_ne fun ht =>
            clash_pat h 4 9 false (by decide) (by decide) h4 h9 h13 ht
          have h17 : f 17 = false := force_ne fun ht =>
            clash_pat h 1 17 true (by decide) (by decide) h1 ht h18 ht
          have h19 : f 19 = false := force_ne fun ht =>
            clash_pat h 1 18 true (by decide) (by decide) h1 h18 ht h18
          have h35 : f 35 = false := force_ne fun ht =>
            clash_pat h 1 35 true (by decide) (by decide) h1 ht h36 ht
          have h52 : f 52 = true := force_ne fun ht =>
            clash_pat h 4 13 false (by decide) (by decide) h4 h13 h17 ht
          have h210 : f 210 = true := force_ne fun ht =>
            clash_pat h 6 35 false (by decide) (by decide) h6 h35 h41 ht
          have h51 : f 51 = false := force_ne fun ht =>
            clash_pat h 1 51 true (by decide) (by decide) h1 ht h52 ht
          have h209 : f 209 = false := force_ne fun ht =>
            clash_pat h 1 209 true (by decide) (by decide) h1 ht h210 ht
          have h20 : f 20 = true := force_ne fun ht =>
            clash_pat h 3 17 false (by decide) (by decide) h3 h17 ht h51
          have h30 : f 30 = true := force_ne fun ht =>
            clash_pat h 11 19 false (by decide) (by decide) h11 h19 ht h209
          have h21 : f 21 = false := force_ne fun ht =>
            clash_pat h 1 20 true (by decide) (by decide) h1 h20 ht h20
          have h2 : f 2 = false := force_ne fun ht =>
            clash_pat h 2 18 true (by decide) (by decide) ht h18 h20 h36
          have h38 : f 38 = true := force_ne fun ht =>
            clash_pat h 2 19 false (by decide) (by decide) h2 h19 h21 ht
          have h82 : f 82 = true := force_ne fun ht =>
            clash_pat h 2 41 false (by decide) (by decide) h2 h41 h43 ht
          have h10 : f 10 = true := force_ne fun ht =>
            clash_pat h 3 7 false (by decide) (by decide) h3 h7 ht h21
          have h80 : f 80 = false := force_ne fun ht =>
            clash_pat h 8 10 true (by decide) (by decide) h8 h10 h18 ht
          have h240 : f 240 = false := force_ne fun ht =>
            clash_pat h 8 30 true (by decide) (by decide) h8 h30 h38 ht
          have h83 : f 83 = false := force_ne fun ht =>
            clash_pat h 1 82 true (by decide) (by decide) h1 h82 ht h82
          exact clash_pat h 3 80 false (by decide) (by decide) h3 h80 h83 h240
      ·
        have h8 : f 8 = false := force_ne fun ht =>
          clash_pat h 1 7 true (by decide) (by decide) h1 h7 ht h7
        have h2 : f 2 = true := force_ne fun ht =>
          clash_pat h 2 4 false (by decide) (by decide) ht h4 h6 h8
        have h10 : f 10 = false := force_ne fun ht =>
          clash_pat h 2 5 true (by decide) (by decide) h2 h5 h7 ht
        have h24 : f 24 = true := force_ne fun ht =>
          clash_pat h 4 6 false (by decide) (by decide) h4 h6 h10 ht
        have h23 : f 23 = false := force_ne fun ht =>
          clash_pat h 1 23 true (by decide) (by decide) h1 ht h24 ht
        have h25 : f 25 = false := force_ne fun ht =>
          clash_pat h 1 24 true (by decide) (by decide) h1 h24 ht h24
        cases h18 : f 18
        ·
          have h9 : f 9 = true := force_ne fun ht =>
            clash_pat h 3 6 false (by decide) (by decide) h3 h6 ht h18
          have h80 : f 80 = true := force_ne fun ht =>
            clash_pat h 8 10 false (by decide) (by decide) h8 h10 h18 ht
          have h14 : f 14 = false := force_ne fun ht =>
            clash_pat h 2 7 true (by decide) (by decide) h2 h7 h9 ht
          have h40 : f 40 = true := force_ne fun ht =>
            clash_pat h 4 10 false (by decide) (by decide) h4 h10 h14 ht
          have h39 : f 39 = false := force_ne fun ht =>
            clash_pat h 1 39 true (by decide) (by decide) h1 ht h40 ht
          have h42 : f 42 = false := force_ne fun ht =>
            clash_pat h 2 40 true (by decide) (by decide) h2 h40 ht h80
          have h17 : f 17 = true := force_ne fun ht =>
            clash_pat h 3 14 false (by decide) (by decide) h3 h14 ht h42
          have h117 : f 117 = true := force_ne fun ht =>
            clash_pat h 3 39 false (by decide) (by decide) h3 h39 h42 ht
          have h16 : f 16 = false := force_ne fun ht =>
            clash_pat h 1 16 true (by decide) (by decide) h1 ht h17 ht
          have h116 : f 116 = false := force_ne fun ht =>
            clash_pat h 1 116 true (by decide) (by decide) h1 ht h117 ht
          have h13 : f 13 = true := force_ne fun ht =>
            clash_pat h 3 13 false (by decide) (by decide) h3 ht h16 h39
          have h22 : f 22 = false := force_ne fun ht =>
            clash_pat h 9 13 true (by decide) (by decide) h9 h13 ht h117
          have h12 : f 12 = false := force_ne fun ht =>
            clash_pat h 1 12 true (by decide) (by decide) h1 ht h13 ht
          have h32 : f 32 = true := force_ne fun ht =>
            clash_pat h 4 8 false (by decide) (by decide) h4 h8 h12 ht
          have h120 : f 120 = true := force_ne fun ht =>
            clash_pat h 10 12 false (by decide) (by decide) h10 h12 h22 ht
          have h33 : f 33 = false := force_ne fun ht =>
            clash_pat h 1 32 true (by decide) (by decide) h1 h32 ht h32
          have h29 : f 29 = true := force_ne fun ht =>
            clash_pat h 4 29 false (by decide) (by decide) h4 ht h33 h116
          exact clash_pat h 5 24 true (by decide) (by decide) h5 h24 h29 h120
        ·
          have h17 : f 17 = false := force_ne fun ht =>
            clash_pat h 1 17 true (by decide) (by decide) h1 ht h18 ht
          have h19 : f 19 = false := force_ne fun ht =>
            clash_pat h 1 18 true (by decide) (by decide) h1 h18 ht h18
          have h76 : f 76 = true := force_ne fun ht =>
            clash_pat h 4 19 false (by decide) (by decide) h4 h19 h23 ht
          have h102 : f 102 = true := force_ne fun ht =>
            clash_pat h 6 17 false (by decide) (by decide) h6 h17 h23 ht
          have h75 : f 75 = false := force_ne fun ht =>
            clash_pat h 1 75 true (by decide) (by decide) h1 ht h76 ht
          have h28 : f 28 = true := force_ne fun ht =>
            clash_pat h 3 25 false (by decide) (by decide) h3 h25 ht h75
          have h27 : f 27 = false := force_ne fun ht =>
            clash_pat h 1 27 true (by decide) (by decide) h1 ht h28 ht
          have h29 : f 29 = false := force_ne fun ht =>
            clash_pat h 1 28 true (by decide) (by decide) h1 h28 ht h28
          have hc100 : f 100 = true := force_ne fun ht =>
            clash_pat h 4 25 false (by decide) (by decide) h4 h25 h29 ht
          have h152 : f 152 = true := force_ne fun ht =>
            clash_pat h 8 19 false (by decide) (by decide) h8 h19 h27 ht
          have h78 : f 78 = false := force_ne fun ht =>
            clash_pat h 2 76 true (by decide) (by decide) h2 h76 ht h152
          have h200 : f 200 = false := force_ne fun ht =>
            clash_pat h 2 100 true (by decide) (by decide) h2 hc100 h102 ht
          have h13 : f 13 = true := force_ne fun ht =>
            clash_pat h 6 13 false (by decide) (by decide) h6 ht h19 h78
          have h33 : f 33 = true := force_ne fun ht =>
            clash_pat h 8 25 false (by decide) (by decide) h8 h25 ht h200
          have h12 : f 12 = false := force_ne fun ht =>
            clash_pat h 1 12 true (by decide) (by decide) h1 ht h13 ht
          have h32 : f 32 = false := force_ne fun ht =>
            clash_pat h 1 32 true (by decide) (by decide) h1 ht h33 ht
          exact clash_pat h 4 8 false (by decide) (by decide) h4 h8 h12 h32
  ·
    have h2 : f 2 = false := force_ne fun ht =>
      clash_pat h 1 2 true (by decide) (by decide) h1 ht h3 ht
    have h4 : f 4 = false := force_ne fun ht =>
      clash_pat h 1 3 true (by decide) (by decide) h1 h3 ht h3
    cases h6 : f 6
    ·
      have h8 : f 8 = true := force_ne fun ht =>
        clash_pat h 2 4 false (by decide) (by decide) h2 h4 h6 ht
      have h7 : f 7 = false := force_ne fun ht =>
        clash_pat h 1 7 true (by decide) (by decide) h1 ht h8 ht
      have h9 : f 9 = false := force_ne fun ht =>
        clash_pat h 1 8 true (by decide) (by decide) h1 h8 ht h8
      have h14 : f 14 = true := force_ne fun ht =>
        clash_pat h 2 7 false (by decide) (by decide) h2 h7 h9 ht
      have h13 : f 13 = false := force_ne fun ht =>
        clash_pat h 1 13 true (by decide) (by decide) h1 ht h14 ht
      have h15 : f 15 = false := force_ne fun ht =>
        clash_pat h 1 14 true (by decide) (by decide) h1 h14 ht h14
      have h26 : f 26 = true := force_ne fun ht =>
        clash_pat h 2 13 false (by decide) (by decide) h2 h13 h15 ht
      have h36 : f 36 = true := force_ne fun ht =>
        clash_pat h 4 9 false (by decide) (by decide) h4 h9 h13 ht
      have h42 : f 42 = true := force_ne fun ht =>
        clash_pat h 6 7 false (by decide) (by decide) h6 h7 h13 ht
      have h54 : f 54 = true := force_ne fun ht =>
        clash_pat h 6 9 false (by decide) (by decide) h6 h9 h15 ht
      have h25 : f 25 = false := force_ne fun ht =>
        clash_pat h 1 25 true (by decide) (by decide) h1 ht h26 ht
      have h27 : f 27 = false := force_ne fun ht =>
        clash_pat h 1 26 true (by decide) (by decide) h1 h26 ht h26
      have h35 : f 35 = false := force_ne fun ht =>
        clash_pat h 1 35 true (by decide) (by decide) h1 ht h36 ht
      have h37 : f 37 = false := force_ne fun ht =>
        clash_pat h 1 36 true (by decide) (by decide) h1 h36 ht h36
      have h43 : f 43 = false := force_ne fun ht =>
        clash_pat h 1 42 true (by decide) (by decide) h1 h42 ht h42
      have h53 : f 53 = false := force_ne fun ht =>
        clash_pat h 1 53 true (by decide) (by decide) h1 ht h54 ht
      have h55 : f 55 = false := force_ne fun ht =>
        clash_pat h 1 54 true (by decide) (by decide) h1 h54 ht h54
      have h106 : f 106 = true := force_ne fun ht =>
        clash_pat h 2 53 false (by decide) (by decide) h2 h53 h55 ht
      have h17 : f 17 = false := force_ne fun ht =>
        clash_pat h 3 14 true (by decide) (by decide) h3 h14 ht h42
      have h222 : f 222 = true := force_ne fun ht =>
        clash_pat h 6 37 false (by decide) (by decide) h6 h37 h43 ht
      have h105 : f 105 = false := force_ne fun ht =>
        clash_pat h 1 105 true (by decide) (by decide) h1 ht h106 ht
      have h30 : f 30 = true := force_ne fun ht =>
        clash_pat h 2 15 false (by decide) (by decide) h2 h15 h17 ht
      have h22 : f 22 = true := force_ne fun ht =>
        clash_pat h 7 15 false (by decide) (by decide) h7 h15 ht h105
      have h21 : f 21 = false := force_ne fun ht =>
        clash_pat h 1 21 true (by decide) (by decide) h1 ht h22 ht
      have h29 : f 29 = false := force_ne fun ht =>
        clash_pat h 1 29 true (by decide) (by decide) h1 ht h30 ht
      have h31 : f 31 = false := force_ne fun ht =>
        clash_pat h 1 30 true (by decide) (by decide) h1 h30 ht h30
      have h58 : f 58 = true := force_ne fun ht =>
        clash_pat h 2 29 false (by decide) (by decide) h2 h29 h31 ht
      have h68 : f 68 = true := force_ne fun ht =>
        clash_pat h 4 17 false (by decide) (by decide) h4 h17 h21 ht
      have h108 : f 108 = true := force_ne fun ht =>
        clash_pat h 4 27 false (by decide) (by decide) h4 h27 h31 ht
      have h90 : f 90 = true := force_ne fun ht =>
        clash_pat h 6 15 false (by decide) (by decide) h6 h15 h21 ht
      have h174 : f 174 = true := force_ne fun ht =>
        clash_pat h 6 29 false (by decide) (by decide) h6 h29 h35 ht
      have h59 : f 59 = false := force_ne fun ht =>
        clash_pat h 1 58 true (by decide) (by decide) h1 h58 ht h58
      have h67 : f 67 = false := force_ne fun ht =>
        clash_pat h 1 67 true (by decide) (by decide) h1 ht h68 ht
      have h175 : f 175 = false := force_ne fun ht =>
        clash_pat h 1 174 true (by decide) (by decide) h1 h174 ht h174
      have h33 : f 33 = false := force_ne fun ht =>
        clash_pat h 3 30 true (by decide) (by decide) h3 h30 ht h90
      have h39 : f 39 = false := force_ne fun ht =>
        clash_pat h 3 36 true (by decide) (by decide) h3 h36 ht h108
      have h220 : f 220 = true := force_ne fun ht =>
        clash_pat h 4 55 false (by decide) (by decide) h4 h55 h59 ht
      have h32 : f 32 = true := force_ne fun ht =>
        clash_pat h 7 25 false (by decide) (by decide) h7 h25 ht h175
      have h10 : f 10 = false := force_ne fun ht =>
        clash_pat h 10 22 true (by decide) (by decide) ht h22 h32 h220
      have h62 : f 62 = true := force_ne fun ht =>
        clash_pat h 2 31 false (by decide) (by decide) h2 h31 h33 ht
      have h74 : f 74 = true := force_ne fun ht =>
        clash_pat h 2 37 false (by decide) (by decide) h2 h37 h39 ht
      have h77 : f 77 = false := force_ne fun ht =>
        clash_pat h 3 74 true (by decide) (by decide) h3 h74 ht h222
      have h24 : f 24 = true := force_ne fun ht =>
        clash_pat h 4 6 false (by decide) (by decide) h4 h6 h10 ht
      have h63 : f 63 = false := force_ne fun ht =>
        clash_pat h 1 62 true (by decide) (by decide) h1 h62 ht h62
      have h11 : f 11 = false := force_ne fun ht =>
        clash_pat h 3 8 true (by decide) (by decide) h3 h8 ht h24
      have h252 : f 252 = true := force_ne fun ht =>
        clash_pat h 4 63 false (by decide) (by decide) h4 h63 h67 ht
      have h18 : f 18 = true := force_ne fun ht =>
        clash_pat h 7 11 false (by decide) (by decide) h7 h11 ht h77
      exact clash_pat h 14 18 true (by decide) (by decide) h14 h18 h32 h252
    ·
      have h5 : f 5 = false := force_ne fun ht =>
        clash_pat h 1 5 true (by decide) (by decide) h1 ht h6 ht
      have h7 : f 7 = false := force_ne fun ht =>
        clash_pat h 1 6 true (by decide) (by decide) h1 h6 ht h6
      have h10 : f 10 = true := force_ne fun ht =>
        clash_pat h 2 5 false (by decide) (by decide) h2 h5 h7 ht
      have h9 : f 9 = false := force_ne fun ht =>
        clash_pat h 1 9 true (by decide) (by decide) h1 ht h10 ht
      have h11 : f 11 = false := force_ne fun ht =>
        clash_pat h 1 10 true (by decide) (by decide) h1 h10 ht h10
      have h14 : f 14 = true := force_ne fun ht =>
        clash_pat h 2 7 false (by decide) (by decide) h2 h7 h9 ht
      have h18 : f 18 = true := force_ne fun ht =>
        clash_pat h 2 9 false (by decide) (by decide) h2 h9 h11 ht
      have h20 : f 20 = true := force_ne fun ht =>
        clash_pat h 4 5 false (by decide) (by decide) h4 h5 h9 ht
      have h28 : f 28 = true := force_ne fun ht =>
        clash_pat h 4 7 false (by decide) (by decide) h4 h7 h11 ht
      have h13 : f 13 = false := force_ne fun ht =>
        clash_pat h 1 13 true (by decide) (by decide) h1 ht h14 ht
      have h15 : f 15 = false := force_ne fun ht =>
        clash_pat h 1 14 true (by decide) (by decide) h1 h14 ht h14
      have h17 : f 17 = false := force_ne fun ht =>
        clash_pat h 1 17 true (by decide) (by decide) h1 ht h18 ht
      have h19 : f 19 = false := force_ne fun ht =>
        clash_pat h 1 18 true (by decide) (by decide) h1 h18 ht h18
      have h21 : f 21 = false := force_ne fun ht =>
        clash_pat h 1 20 true (by decide) (by decide) h1 h20 ht h20
      have h27 : f 27 = false := force_ne fun ht =>
        clash_pat h 1 27 true (by decide) (by decide) h1 ht h28 ht
      have h29 : f 29 = false := force_ne fun ht =>
        clash_pat h 1 28 true (by decide) (by decide) h1 h28 ht h28
      have h22 : f 22 = true := force_ne fun ht =>
        clash_pat h 2 11 false (by decide) (by decide) h2 h11 h13 ht
      have h30 : f 30 = true := force_ne fun ht =>
        clash_pat h 2 15 false (by decide) (by decide) h2 h15 h17 ht
      have h34 : f 34 = true := force_ne fun ht =>
        clash_pat h 2 17 false (by decide) (by decide) h2 h17 h19 ht
      have h60 : f 60 = true := force_ne fun ht =>
        clash_pat h 4 15 false (by decide) (by decide) h4 h15 h19 ht
      have h16 : f 16 = false := force_ne fun ht =>
        clash_pat h 6 10 true (by decide) (by decide) h6 h10 ht h60
      have h168 : f 168 = false := force_ne fun ht =>
        clash_pat h 6 28 true (by decide) (by decide) h6 h28 h34 ht
      have h8 : f 8 = true := force_ne fun ht =>
        clash_pat h 8 21 false (by decide) (by decide) ht h21 h29 h168
      have h176 : f 176 = false := force_ne fun ht =>
        clash_pat h 8 22 true (by decide) (by decide) h8 h22 h30 ht
      exact clash_pat h 11 16 false (by decide) (by decide) h11 h16 h27 h176

private lemma eq_of_beq_fin2 {a b z : Fin 2} (h : (a == z) = (b == z)) : a = b := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  rcases z with ⟨z, hz⟩
  ext
  simp only [BEq.beq, decide_eq_decide] at h
  omega

private lemma two_colours_aux : TwoColours := by
  intro r c hr
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · let f : ℕ → Bool := fun n => c n == c 1
    by_contra hno
    have hav : Avoids f := by
      intro x y hx hxy ⟨hy, hs, hp⟩
      refine hno ⟨x, y, hx, lt_trans hx hxy, ne_of_lt hxy, ?_, ?_, ?_⟩
      · exact eq_of_beq_fin2 hy
      · exact eq_of_beq_fin2 hs
      · exact eq_of_beq_fin2 hp
    exact avoids_false hav (by simp [f])
  · rcases Nat.eq_zero_or_pos r with rfl | hpos
    · exact Fin.elim0 (c 0)
    · have hr1 : r = 1 := by omega
      subst hr1
      exact ⟨1, 2, by decide, by decide, by decide, Subsingleton.elim _ _,
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end HindmanSumsProductsProof

theorem BR.solution : Boundless.Problems.Curated.HindmanSumsProducts.TwoColours :=
  HindmanSumsProductsProof.two_colours_aux
