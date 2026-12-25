import Boundless.Problems.Curated.RectilinearCrossingK28
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Boundless.Problems.Curated.RectilinearCrossingK28

private def pxNat (i : Nat) : Nat :=
  if i < 14 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          826998
        else
          if i = 1 then 818351 else 869525
      else
        if i < 5 then
          if i = 3 then 818079 else 820969
        else
          if i = 5 then 827316 else 822765
    else
      if i < 10 then
        if i < 8 then
          836465
        else
          if i = 8 then 853547 else 894870
      else
        if i < 12 then
          if i = 10 then 815194 else 806304
        else
          if i = 12 then 0 else 814060
  else
    if i < 21 then
      if i < 17 then
        if i < 15 then
          810605
        else
          if i = 15 then 813578 else 761468
      else
        if i < 19 then
          if i = 17 then 789769 else 741305
        else
          if i = 19 then 844474 else 818251
    else
      if i < 24 then
        if i < 22 then
          816680
        else
          if i = 22 then 816343 else 818656
      else
        if i < 26 then
          if i = 24 then 818387 else 820970
        else
          if i = 26 then 1013750 else 824021

private def pyNat (i : Nat) : Nat :=
  if i < 14 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          334184
        else
          if i = 1 then 404219 else 0
      else
        if i < 5 then
          if i = 3 then 413466 else 412758
        else
          if i = 5 then 419309 else 416491
    else
      if i < 10 then
        if i < 8 then
          424999
        else
          if i = 8 then 437934 else 468929
      else
        if i < 12 then
          if i = 10 then 411634 else 417132
        else
          if i = 12 then 749927 else 414455
  else
    if i < 21 then
      if i < 17 then
        if i < 15 then
          414302
        else
          if i = 15 then 414356 else 435096
      else
        if i < 19 then
          if i = 17 then 423102 else 443417
        else
          if i = 19 then 431506 else 410198
    else
      if i < 24 then
        if i < 22 then
          408143
        else
          if i = 22 then 408496 else 405834
      else
        if i < 26 then
          if i = 24 then 397808 else 382481
        else
          if i = 26 then 557514 else 357097

private def px (i : Fin 28) : ℤ := (pxNat i.val : ℤ)
private def py (i : Fin 28) : ℤ := (pyNat i.val : ℤ)
private def pts (i : Fin 28) : ℝ × ℝ := ((px i : ℝ), (py i : ℝ))

private def orientZ (i j k : Fin 28) : ℤ :=
  (px j - px i) * (py k - py i) - (py j - py i) * (px k - px i)

private def omR0 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          0
        else
          if j = 1 then 191364096 else 110625786
      else
        if j < 5 then
          if j = 3 then 200801282 else 200801290
        else
          if j = 5 then 200801370 else 200801306
    else
      if j < 10 then
        if j < 8 then
          200801402
        else
          if j = 8 then 201325818 else 201326074
      else
        if j < 12 then
          if j = 10 then 522244 else 462852
        else
          if j = 12 then 4 else 514052
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          464900
        else
          if j = 15 then 481284 else 266244
      else
        if j < 19 then
          if j = 17 then 331780 else 4100
        else
          if j = 19 then 200801530 else 199752706
    else
      if j < 24 then
        if j < 22 then
          4717572
        else
          if j = 22 then 523268 else 191364098
      else
        if j < 26 then
          if j = 24 then 6814724 else 157809664
        else
          if j = 26 then 201326586 else 23591940

private def omR1 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          77071356
        else
          if j = 1 then 0 else 77071352
      else
        if j < 5 then
          if j = 3 then 23591936 else 16251912
        else
          if j = 5 then 16251992 else 16251928
    else
      if j < 10 then
        if j < 8 then
          16252024
        else
          if j = 8 then 16776440 else 16776696
      else
        if j < 12 then
          if j = 10 then 191354885 else 185012229
        else
          if j = 12 then 184549381 else 191355909
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          185014277
        else
          if j = 15 then 185030661 else 184815621
      else
        if j < 19 then
          if j = 17 then 184881157 else 184553477
        else
          if j = 19 then 16252152 else 23591944
    else
      if j < 24 then
        if j < 22 then
          189257733
        else
          if j = 22 then 185063429 else 7863304
      else
        if j < 26 then
          if j = 24 then 243794933 else 77071357
        else
          if j = 26 then 16777208 else 110625789

private def omR2 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          157809664
        else
          if j = 1 then 191364097 else 0
      else
        if j < 5 then
          if j = 3 then 200801283 else 200801291
        else
          if j = 5 then 200801371 else 200801307
    else
      if j < 10 then
        if j < 8 then
          200801403
        else
          if j = 8 then 201325819 else 201326075
      else
        if j < 12 then
          if j = 10 then 522240 else 462848
        else
          if j = 12 then 0 else 514048
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          464896
        else
          if j = 15 then 481280 else 266240
      else
        if j < 19 then
          if j = 17 then 331776 else 4096
        else
          if j = 19 then 200801531 else 199752707
    else
      if j < 24 then
        if j < 22 then
          4717568
        else
          if j = 22 then 523264 else 191364099
      else
        if j < 26 then
          if j = 24 then 6814720 else 157809665
        else
          if j = 26 then 201326587 else 23591936

private def omR3 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          67634164
        else
          if j = 1 then 244843509 else 67634160
      else
        if j < 5 then
          if j = 3 then 0 else 68107232
        else
          if j = 5 then 68156224 else 68157184
    else
      if j < 10 then
        if j < 8 then
          68156256
        else
          if j = 8 then 67632640 else 67632128
      else
        if j < 12 then
          if j = 10 then 200278199 else 200336391
        else
          if j = 12 then 200797191 else 200328199
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          200279063
        else
          if j = 15 then 200295447 else 200469511
      else
        if j < 19 then
          if j = 17 then 200338439 else 200535047
        else
          if j = 19 then 67632896 else 243794933
    else
      if j < 24 then
        if j < 22 then
          261620727
        else
          if j = 22 then 263717879 else 235406325
      else
        if j < 26 then
          if j = 24 then 244843511 else 201851893
        else
          if j = 26 then 523264 else 67634165

private def omR4 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          67634148
        else
          if j = 1 then 252183525 else 67634144
      else
        if j < 5 then
          if j = 3 then 200328199 else 0
        else
          if j = 5 then 5766216 else 7863304
    else
      if j < 10 then
        if j < 8 then
          1047656
        else
          if j = 8 then 1047784 else 1048040
      else
        if j < 12 then
          if j = 10 then 200278023 else 200336399
        else
          if j = 12 then 200797199 else 200328207
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          200279047
        else
          if j = 15 then 200295431 else 200469519
      else
        if j < 19 then
          if j = 17 then 200338447 else 200535055
        else
          if j = 19 then 523368 else 262669191
    else
      if j < 24 then
        if j < 22 then
          260572071
        else
          if j = 22 then 263717767 else 252183527
      else
        if j < 26 then
          if j = 24 then 235406309 else 201851877
        else
          if j = 26 then 1048552 else 67634149

private def omR5 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          67634052
        else
          if j = 1 then 252183429 else 67634048
      else
        if j < 5 then
          if j = 3 then 200279191 else 262669191
        else
          if j = 5 then 0 else 200279071
    else
      if j < 10 then
        if j < 8 then
          68156224
        else
          if j = 8 then 68157000 else 67632200
      else
        if j < 12 then
          if j = 10 then 200278167 else 200336479
        else
          if j = 12 then 200797279 else 200279135
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          200320095
        else
          if j = 15 then 200287327 else 200469599
      else
        if j < 19 then
          if j = 17 then 200338527 else 200535135
        else
          if j = 19 then 67632712 else 262669207
    else
      if j < 24 then
        if j < 22 then
          260572039
        else
          if j = 22 then 263717783 else 252183431
      else
        if j < 26 then
          if j = 24 then 235406213 else 201851781
        else
          if j = 26 then 523336 else 67634053

private def omR6 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          67634084
        else
          if j = 1 then 252183461 else 67634080
      else
        if j < 5 then
          if j = 3 then 200278199 else 260572071
        else
          if j = 5 then 68156288 else 0
    else
      if j < 10 then
        if j < 8 then
          68156160
        else
          if j = 8 then 67632648 else 67632136
      else
        if j < 12 then
          if j = 10 then 200278207 else 200336415
        else
          if j = 12 then 200797215 else 200279071
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          200320031
        else
          if j = 15 then 200287263 else 200469535
      else
        if j < 19 then
          if j = 17 then 200338463 else 200535071
        else
          if j = 19 then 67632904 else 260572087
    else
      if j < 24 then
        if j < 22 then
          261620663
        else
          if j = 22 then 263717815 else 252183463
      else
        if j < 26 then
          if j = 24 then 235406245 else 201851813
        else
          if j = 26 then 523272 else 67634085

private def omR7 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          67633924
        else
          if j = 1 then 252183301 else 67633920
      else
        if j < 5 then
          if j = 3 then 200279063 else 267387655
        else
          if j = 5 then 200279071 else 200279103
    else
      if j < 10 then
        if j < 8 then
          0
        else
          if j = 8 then 1047656 else 1047912
      else
        if j < 12 then
          if j = 10 then 200278039 else 200336511
        else
          if j = 12 then 200797311 else 200279167
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          200320127
        else
          if j = 15 then 200287359 else 200469631
      else
        if j < 19 then
          if j = 17 then 200338559 else 200535167
        else
          if j = 19 then 523384 else 266863367
    else
      if j < 24 then
        if j < 22 then
          260571911
        else
          if j = 22 then 262669063 else 252183303
      else
        if j < 26 then
          if j = 24 then 235406085 else 201851653
        else
          if j = 26 then 1048424 else 67633925

private def omR8 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          67109380
        else
          if j = 1 then 251658757 else 67109376
      else
        if j < 5 then
          if j = 3 then 200802551 else 267387399
        else
          if j = 5 then 200278167 else 200802487
    else
      if j < 10 then
        if j < 8 then
          267387415
        else
          if j = 8 then 0 else 1047656
      else
        if j < 12 then
          if j = 10 then 200802559 else 200860927
        else
          if j = 12 then 201321727 else 200803583
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          200844543
        else
          if j = 15 then 200811775 else 200994047
      else
        if j < 19 then
          if j = 17 then 200862975 else 201059583
        else
          if j = 19 then 200278199 else 266338823
    else
      if j < 24 then
        if j < 22 then
          260047367
        else
          if j = 22 then 262144519 else 251658759
      else
        if j < 26 then
          if j = 24 then 234881541 else 201327109
        else
          if j = 26 then 1048168 else 67109381

private def omR9 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          67108868
        else
          if j = 1 then 251658245 else 67108864
      else
        if j < 5 then
          if j = 3 then 200802807 else 267386887
        else
          if j = 5 then 200802711 else 200802743
    else
      if j < 10 then
        if j < 8 then
          267386903
        else
          if j = 8 then 267387031 else 0
      else
        if j < 12 then
          if j = 10 then 200802815 else 200861183
        else
          if j = 12 then 201321983 else 200803839
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          200844799
        else
          if j = 15 then 200812031 else 200994303
      else
        if j < 19 then
          if j = 17 then 200863231 else 201059839
        else
          if j = 19 then 200278423 else 266338311
    else
      if j < 24 then
        if j < 22 then
          260046855
        else
          if j = 22 then 262144007 else 251658247
      else
        if j < 26 then
          if j = 24 then 234881029 else 201326597
        else
          if j = 26 then 1047656 else 67108869

private def omR10 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          267912186
        else
          if j = 1 then 77079544 else 267912187
      else
        if j < 5 then
          if j = 3 then 68156224 else 68156392
        else
          if j = 5 then 68156232 else 68156160
    else
      if j < 10 then
        if j < 8 then
          68156264
        else
          if j = 8 then 67631616 else 67631104
      else
        if j < 12 then
          if j = 10 then 0 else 199708679
        else
          if j = 12 then 200278023 else 189257733
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          199692295
        else
          if j = 15 then 191322119 else 200544263
      else
        if j < 19 then
          if j = 17 then 200609799 else 200282119
        else
          if j = 19 then 67631872 else 67693560
    else
      if j < 24 then
        if j < 22 then
          77079546
        else
          if j = 22 then 79168506 else 68723704
      else
        if j < 26 then
          if j = 24 then 83362810 else 100140026
        else
          if j = 26 then 522240 else 133694458

private def omR11 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          267970554
        else
          if j = 1 then 83421176 else 267970555
      else
        if j < 5 then
          if j = 3 then 68097008 else 68096992
        else
          if j = 5 then 68096896 else 68096928
    else
      if j < 10 then
        if j < 8 then
          68096768
        else
          if j = 8 then 67572224 else 67571712
      else
        if j < 12 then
          if j = 10 then 68723704 else 0
        else
          if j = 12 then 200754183 else 68097016
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          68724728
        else
          if j = 15 then 67974136 else 200426503
      else
        if j < 19 then
          if j = 17 then 200328199 else 200492039
        else
          if j = 19 then 67572480 else 67675128
    else
      if j < 24 then
        if j < 22 then
          72935416
        else
          if j = 22 then 68741112 else 75032568
      else
        if j < 26 then
          if j = 24 then 83421178 else 100198394
        else
          if j = 26 then 462848 else 133752826

private def omR12 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          268431354
        else
          if j = 1 then 83881976 else 268431355
      else
        if j < 5 then
          if j = 3 then 67634160 else 67634144
        else
          if j = 5 then 67634048 else 67634080
    else
      if j < 10 then
        if j < 8 then
          67633920
        else
          if j = 8 then 67109376 else 67108864
      else
        if j < 12 then
          if j = 10 then 68152312 else 67675128
        else
          if j = 12 then 0 else 67634168
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          68135928
        else
          if j = 15 then 67642360 else 67677176
      else
        if j < 19 then
          if j = 17 then 68004856 else 67742712
        else
          if j = 19 then 67109632 else 68153336
    else
      if j < 24 then
        if j < 22 then
          73396216
        else
          if j = 22 then 69201912 else 75493368
      else
        if j < 26 then
          if j = 24 then 83881978 else 100659194
        else
          if j = 26 then 0 else 134213626

private def omR13 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          267913210
        else
          if j = 1 then 77071352 else 267913211
      else
        if j < 5 then
          if j = 3 then 68099056 else 68099040
        else
          if j = 5 then 68148096 else 68148128
    else
      if j < 10 then
        if j < 8 then
          68147968
        else
          if j = 8 then 67623424 else 67622912
      else
        if j < 12 then
          if j = 10 then 79168506 else 200328199
        else
          if j = 12 then 200788999 else 0
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          200311839
        else
          if j = 15 then 200279071 else 200461319
      else
        if j < 19 then
          if j = 17 then 200330247 else 200526855
        else
          if j = 19 then 67623680 else 67634168
    else
      if j < 24 then
        if j < 22 then
          77071354
        else
          if j = 22 then 79169530 else 68682744
      else
        if j < 26 then
          if j = 24 then 83363834 else 100141050
        else
          if j = 26 then 514048 else 133695482

private def omR14 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          267954170
        else
          if j = 1 then 83404792 else 267954171
      else
        if j < 5 then
          if j = 3 then 68140000 else 68140008
        else
          if j = 5 then 68098944 else 68098976
    else
      if j < 10 then
        if j < 8 then
          68098816
        else
          if j = 8 then 67574272 else 67573760
      else
        if j < 12 then
          if j = 10 then 68725752 else 199692295
        else
          if j = 12 then 200279047 else 68099040
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          0
        else
          if j = 15 then 68107232 else 200676359
      else
        if j < 19 then
          if j = 17 then 200545287 else 200283143
        else
          if j = 19 then 67574528 else 67677176
    else
      if j < 24 then
        if j < 22 then
          72919032
        else
          if j = 22 then 68724728 else 75016184
      else
        if j < 26 then
          if j = 24 then 83404794 else 100182010
        else
          if j = 26 then 464896 else 133736442

private def omR15 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          267921402
        else
          if j = 1 then 83372024 else 267921403
      else
        if j < 5 then
          if j = 3 then 68107232 else 68107240
        else
          if j = 5 then 68115328 else 68115360
    else
      if j < 10 then
        if j < 8 then
          68115200
        else
          if j = 8 then 67590656 else 67590144
      else
        if j < 12 then
          if j = 10 then 77079544 else 200426503
        else
          if j = 12 then 200756231 else 68115424
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          200279071
        else
          if j = 15 then 0 else 200428551
      else
        if j < 19 then
          if j = 17 then 200295431 else 200494087
        else
          if j = 19 then 67590912 else 67642360
    else
      if j < 24 then
        if j < 22 then
          77080568
        else
          if j = 22 then 79177720 else 68690936
      else
        if j < 26 then
          if j = 24 then 83372026 else 100149242
        else
          if j = 26 then 481280 else 133703674

private def omR16 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          268103674
        else
          if j = 1 then 83554296 else 268103675
      else
        if j < 5 then
          if j = 3 then 67900400 else 67900384
        else
          if j = 5 then 67900288 else 67900320
    else
      if j < 10 then
        if j < 8 then
          67900160
        else
          if j = 8 then 67375616 else 67375104
      else
        if j < 12 then
          if j = 10 then 67824632 else 67941368
        else
          if j = 12 then 200688647 else 67900408
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          67677176
        else
          if j = 15 then 67908600 else 0
      else
        if j < 19 then
          if j = 17 then 67693560 else 200426503
        else
          if j = 19 then 67375872 else 67825656
    else
      if j < 24 then
        if j < 22 then
          73068536
        else
          if j = 22 then 68874232 else 75165688
      else
        if j < 26 then
          if j = 24 then 83554298 else 100331514
        else
          if j = 26 then 266240 else 133885946

private def omR17 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          267972602
        else
          if j = 1 then 83423224 else 267972603
      else
        if j < 5 then
          if j = 3 then 67965936 else 67965920
        else
          if j = 5 then 67965824 else 67965856
    else
      if j < 10 then
        if j < 8 then
          67965696
        else
          if j = 8 then 67441152 else 67440640
      else
        if j < 12 then
          if j = 10 then 67693560 else 67974136
        else
          if j = 12 then 200295431 else 67965944
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          67742712
        else
          if j = 15 then 67976184 else 200545287
      else
        if j < 19 then
          if j = 17 then 0 else 200299527
        else
          if j = 19 then 67441408 else 67694584
    else
      if j < 24 then
        if j < 22 then
          72937464
        else
          if j = 22 then 68743160 else 75034616
      else
        if j < 26 then
          if j = 24 then 83423226 else 100200442
        else
          if j = 26 then 331776 else 133754874

private def omR18 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          268169210
        else
          if j = 1 then 83619832 else 268169211
      else
        if j < 5 then
          if j = 3 then 67638256 else 67638240
        else
          if j = 5 then 67638144 else 67638176
    else
      if j < 10 then
        if j < 8 then
          67638016
        else
          if j = 8 then 67113472 else 67112960
      else
        if j < 12 then
          if j = 10 then 67890168 else 67679224
        else
          if j = 12 then 200426503 else 67638264
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          67873784
        else
          if j = 15 then 67646456 else 67681272
      else
        if j < 19 then
          if j = 17 then 67742712 else 0
        else
          if j = 19 then 67113728 else 67891192
    else
      if j < 24 then
        if j < 22 then
          73134072
        else
          if j = 22 then 68939768 else 75231224
      else
        if j < 26 then
          if j = 24 then 83619834 else 100397050
        else
          if j = 26 then 4096 else 133951482

private def omR19 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          67109636
        else
          if j = 1 then 251659013 else 67109632
      else
        if j < 5 then
          if j = 3 then 200278263 else 267387783
        else
          if j = 5 then 200278423 else 200278199
    else
      if j < 10 then
        if j < 8 then
          267387655
        else
          if j = 8 then 67632712 else 67632232
      else
        if j < 12 then
          if j = 10 then 200278271 else 200336639
        else
          if j = 12 then 200797439 else 200279295
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          200320255
        else
          if j = 15 then 200287487 else 200469759
      else
        if j < 19 then
          if j = 17 then 200338687 else 200535295
        else
          if j = 19 then 0 else 266339079
    else
      if j < 24 then
        if j < 22 then
          260047623
        else
          if j = 22 then 262144775 else 251659015
      else
        if j < 26 then
          if j = 24 then 234881797 else 201327365
        else
          if j = 26 then 523368 else 67109637

private def omR20 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          67634172
        else
          if j = 1 then 243794933 else 67634168
      else
        if j < 5 then
          if j = 3 then 23591938 else 4717672
        else
          if j = 5 then 4717640 else 6814728
    else
      if j < 10 then
        if j < 8 then
          523384
        else
          if j = 8 then 1047800 else 1048056
      else
        if j < 12 then
          if j = 10 then 199692295 else 199709703
        else
          if j = 12 then 199229447 else 199744519
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          199693319
        else
          if j = 15 then 199711751 else 199495687
      else
        if j < 19 then
          if j = 17 then 199561223 else 199233543
        else
          if j = 19 then 523512 else 0
    else
      if j < 24 then
        if j < 22 then
          260572087
        else
          if j = 22 then 262669191 else 235406333
      else
        if j < 26 then
          if j = 24 then 243794935 else 201851901
        else
          if j = 26 then 1048568 else 67634173

private def omR21 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          261620730
        else
          if j = 1 then 77080568 else 261620731
      else
        if j < 5 then
          if j = 3 then 4717568 else 5766216
        else
          if j = 5 then 5766232 else 4717576
    else
      if j < 10 then
        if j < 8 then
          5766264
        else
          if j = 8 then 6290680 else 6290936
      else
        if j < 12 then
          if j = 10 then 189257733 else 193400839
        else
          if j = 12 then 192937991 else 189258757
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          193402887
        else
          if j = 15 then 189224967 else 193204231
      else
        if j < 19 then
          if j = 17 then 193269767 else 192942087
        else
          if j = 19 then 5766392 else 4717640
    else
      if j < 24 then
        if j < 22 then
          0
        else
          if j = 22 then 193419271 else 68724728
      else
        if j < 26 then
          if j = 24 then 110625786 else 77071354
        else
          if j = 26 then 6291448 else 127403002

private def omR22 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          263717882
        else
          if j = 1 then 79177720 else 263717883
      else
        if j < 5 then
          if j = 3 then 523264 else 523368
        else
          if j = 5 then 523336 else 523272
    else
      if j < 10 then
        if j < 8 then
          1571960
        else
          if j = 8 then 2096376 else 2096632
      else
        if j < 12 then
          if j = 10 then 185071621 else 195497991
        else
          if j = 12 then 195035143 else 185063429
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          195500039
        else
          if j = 15 then 185030663 else 195301383
      else
        if j < 19 then
          if j = 17 then 195366919 else 195039239
        else
          if j = 19 then 1572088 else 523384
    else
      if j < 24 then
        if j < 22 then
          68724728
        else
          if j = 22 then 0 else 70821880
      else
        if j < 26 then
          if j = 24 then 79168506 else 95945722
        else
          if j = 26 then 2097144 else 129500154

private def omR23 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          68682748
        else
          if j = 1 then 252183541 else 68682744
      else
        if j < 5 then
          if j = 3 then 24640514 else 7863304
        else
          if j = 5 then 7863384 else 7863320
    else
      if j < 10 then
        if j < 8 then
          7863416
        else
          if j = 8 then 8387832 else 8388088
      else
        if j < 12 then
          if j = 10 then 191322119 else 185012231
        else
          if j = 12 then 184549383 else 191355911
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          185014279
        else
          if j = 15 then 191323143 else 184815623
      else
        if j < 19 then
          if j = 17 then 184881159 else 184553479
        else
          if j = 19 then 7863544 else 23591938
    else
      if j < 24 then
        if j < 22 then
          189224967
        else
          if j = 22 then 185030663 else 0
      else
        if j < 26 then
          if j = 24 then 235406325 else 202900477
        else
          if j = 26 then 8388600 else 68682749

private def omR24 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          244843514
        else
          if j = 1 then 7863304 else 244843515
      else
        if j < 5 then
          if j = 3 then 6814720 else 16251914
        else
          if j = 5 then 16251994 else 16251930
    else
      if j < 10 then
        if j < 8 then
          16252026
        else
          if j = 8 then 16776442 else 16776698
      else
        if j < 12 then
          if j = 10 then 168294405 else 168235013
        else
          if j = 12 then 167772165 else 168286213
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          168237061
        else
          if j = 15 then 168253445 else 168038405
      else
        if j < 19 then
          if j = 17 then 168103941 else 167776261
        else
          if j = 19 then 16252154 else 6814728
    else
      if j < 24 then
        if j < 22 then
          138935301
        else
          if j = 22 then 168295429 else 7863306
      else
        if j < 26 then
          if j = 24 then 0 else 79168506
        else
          if j = 26 then 16777210 else 110625786

private def omR25 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          77071358
        else
          if j = 1 then 157809664 else 77071354
      else
        if j < 5 then
          if j = 3 then 33029122 else 33029130
        else
          if j = 5 then 33029210 else 33029146
    else
      if j < 10 then
        if j < 8 then
          33029242
        else
          if j = 8 then 33553658 else 33553914
      else
        if j < 12 then
          if j = 10 then 134739973 else 134680581
        else
          if j = 12 then 134217733 else 134731781
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          134682629
        else
          if j = 15 then 134699013 else 134483973
      else
        if j < 19 then
          if j = 17 then 134549509 else 134221829
        else
          if j = 19 then 33029370 else 31980546
    else
      if j < 24 then
        if j < 22 then
          155712517
        else
          if j = 22 then 134740997 else 23591938
      else
        if j < 26 then
          if j = 24 then 138935301 else 0
        else
          if j = 26 then 33554426 else 77071357

private def omR26 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          4
        else
          if j = 1 then 184549381 else 0
      else
        if j < 5 then
          if j = 3 then 200803319 else 200278023
        else
          if j = 5 then 200803223 else 200803255
    else
      if j < 10 then
        if j < 8 then
          200278039
        else
          if j = 8 then 200278167 else 200278423
      else
        if j < 12 then
          if j = 10 then 200803327 else 200861695
        else
          if j = 12 then 201322495 else 200804351
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          200845311
        else
          if j = 15 then 200812543 else 200994815
      else
        if j < 19 then
          if j = 17 then 200863743 else 201060351
        else
          if j = 19 then 200278935 else 199229447
    else
      if j < 24 then
        if j < 22 then
          192937991
        else
          if j = 22 then 195035143 else 184549383
      else
        if j < 26 then
          if j = 24 then 167772165 else 134217733
        else
          if j = 26 then 0 else 5

private def omR27 (j : Nat) : Nat :=
  if j < 14 then
    if j < 7 then
      if j < 3 then
        if j < 1 then
          110625786
        else
          if j = 1 then 23591936 else 110625787
      else
        if j < 5 then
          if j = 3 then 66583554 else 66583562
        else
          if j = 5 then 66583642 else 66583578
    else
      if j < 10 then
        if j < 8 then
          66583674
        else
          if j = 8 then 67108090 else 67108346
      else
        if j < 12 then
          if j = 10 then 522245 else 462853
        else
          if j = 12 then 5 else 514053
  else
    if j < 21 then
      if j < 17 then
        if j < 15 then
          464901
        else
          if j = 15 then 481285 else 266245
      else
        if j < 19 then
          if j = 17 then 331781 else 4101
        else
          if j = 19 then 66583802 else 65534978
    else
      if j < 24 then
        if j < 22 then
          4717573
        else
          if j = 22 then 523269 else 57146370
      else
        if j < 26 then
          if j = 24 then 6814725 else 23591938
        else
          if j = 26 then 67108858 else 0

private def omRowNat (i j : Nat) : Nat :=
  if i < 14 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          omR0 j
        else
          if i = 1 then omR1 j else omR2 j
      else
        if i < 5 then
          if i = 3 then omR3 j else omR4 j
        else
          if i = 5 then omR5 j else omR6 j
    else
      if i < 10 then
        if i < 8 then
          omR7 j
        else
          if i = 8 then omR8 j else omR9 j
      else
        if i < 12 then
          if i = 10 then omR10 j else omR11 j
        else
          if i = 12 then omR12 j else omR13 j
  else
    if i < 21 then
      if i < 17 then
        if i < 15 then
          omR14 j
        else
          if i = 15 then omR15 j else omR16 j
      else
        if i < 19 then
          if i = 17 then omR17 j else omR18 j
        else
          if i = 19 then omR19 j else omR20 j
    else
      if i < 24 then
        if i < 22 then
          omR21 j
        else
          if i = 22 then omR22 j else omR23 j
      else
        if i < 26 then
          if i = 24 then omR24 j else omR25 j
        else
          if i = 26 then omR26 j else omR27 j

private def omRow (i j : Fin 28) : Nat := omRowNat i.val j.val

private def orientZNat (i j k : Nat) : ℤ :=
  ((pxNat j : ℤ) - (pxNat i : ℤ)) * ((pyNat k : ℤ) - (pyNat i : ℤ)) -
    ((pyNat j : ℤ) - (pyNat i : ℤ)) * ((pxNat k : ℤ) - (pxNat i : ℤ))

private theorem orientZ_eq_nat (i j k : Fin 28) :
    orientZ i j k = orientZNat i.val j.val k.val := rfl

private theorem orient_eq_cast (i j k : Fin 28) :
    orient (pts i) (pts j) (pts k) = (orientZ i j k : ℝ) := by
  unfold orient pts orientZ
  push_cast
  ring

private def checkTripleNat (i j k : Nat) : Bool :=
  let o := orientZNat i j k
  let pos := decide (0 < o)
  let neg := decide (o < 0)
  (pos || neg) &&
  ((omRowNat i j).testBit k == pos) &&
  ((omRowNat j k).testBit i == pos) &&
  ((omRowNat k i).testBit j == pos) &&
  ((omRowNat j i).testBit k == neg) &&
  ((omRowNat i k).testBit j == neg) &&
  ((omRowNat k j).testBit i == neg)

private def allCount (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | lo, d + 1 => f lo && allCount f (lo + 1) d

private theorem allCount_true {f : Nat → Bool} :
    ∀ {lo d}, allCount f lo d = true → ∀ n, lo ≤ n → n < lo + d → f n = true
  | _, 0, _, _, hlo, hhi => by omega
  | lo, d + 1, h, n, hlo, hhi => by
    simp only [allCount, Bool.and_eq_true] at h
    by_cases hEq : n = lo
    · subst hEq; exact h.1
    · exact allCount_true h.2 n (by omega) (by omega)

private def checkRowNat (i : Nat) : Bool :=
  allCount (fun j => allCount (fun k => checkTripleNat i j k) (j + 1) (27 - j))
    (i + 1) (27 - i)

private theorem checkRowNat_all :
    ∀ i : Nat, i < 28 → checkRowNat i = true := by
  have h0 : checkRowNat 0 = true := by decide
  have h1 : checkRowNat 1 = true := by decide
  have h2 : checkRowNat 2 = true := by decide
  have h3 : checkRowNat 3 = true := by decide
  have h4 : checkRowNat 4 = true := by decide
  have h5 : checkRowNat 5 = true := by decide
  have h6 : checkRowNat 6 = true := by decide
  have h7 : checkRowNat 7 = true := by decide
  have h8 : checkRowNat 8 = true := by decide
  have h9 : checkRowNat 9 = true := by decide
  have h10 : checkRowNat 10 = true := by decide
  have h11 : checkRowNat 11 = true := by decide
  have h12 : checkRowNat 12 = true := by decide
  have h13 : checkRowNat 13 = true := by decide
  have h14 : checkRowNat 14 = true := by decide
  have h15 : checkRowNat 15 = true := by decide
  have h16 : checkRowNat 16 = true := by decide
  have h17 : checkRowNat 17 = true := by decide
  have h18 : checkRowNat 18 = true := by decide
  have h19 : checkRowNat 19 = true := by decide
  have h20 : checkRowNat 20 = true := by decide
  have h21 : checkRowNat 21 = true := by decide
  have h22 : checkRowNat 22 = true := by decide
  have h23 : checkRowNat 23 = true := by decide
  have h24 : checkRowNat 24 = true := by decide
  have h25 : checkRowNat 25 = true := by decide
  have h26 : checkRowNat 26 = true := by decide
  have h27 : checkRowNat 27 = true := by decide
  intro i hi
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | 12 => exact h12 | 13 => exact h13 | 14 => exact h14 | 15 => exact h15
  | 16 => exact h16 | 17 => exact h17 | 18 => exact h18 | 19 => exact h19
  | 20 => exact h20 | 21 => exact h21 | 22 => exact h22 | 23 => exact h23
  | 24 => exact h24 | 25 => exact h25 | 26 => exact h26 | 27 => exact h27
  | _ + 28 => omega

private theorem checkTripleNat_ok {i j k : Fin 28}
    (hij : i.val < j.val) (hjk : j.val < k.val) :
    checkTripleNat i.val j.val k.val = true := by
  have hi := checkRowNat_all i.val i.isLt
  have hj := allCount_true hi j.val (by omega) (by omega)
  exact allCount_true hj k.val (by omega) (by omega)

private theorem omRow_diag_zero_all :
    allCount (fun i =>
      allCount (fun j =>
        !(omRowNat i j).testBit i && !(omRowNat i j).testBit j) 0 28) 0 28 = true := by
  decide

private theorem omRow_diag_false (i j : Fin 28) :
    (omRowNat i.val j.val).testBit i.val = false ∧
    (omRowNat i.val j.val).testBit j.val = false := by
  have h1 := allCount_true omRow_diag_zero_all i.val (Nat.zero_le _) i.isLt
  have h2 := allCount_true h1 j.val (Nat.zero_le _) j.isLt
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  exact h2

private theorem orientZ_ne_zero_ordered {i j k : Fin 28}
    (hij : i.val < j.val) (hjk : j.val < k.val) : orientZ i j k ≠ 0 := by
  have h := checkTripleNat_ok hij hjk
  unfold checkTripleNat at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rw [orientZ_eq_nat]
  rcases h.1.1.1.1.1.1 with hp | hn <;> omega

private theorem pts_genPos : GenPos pts := by
  intro i j k hij hjk hik
  rw [orient_eq_cast]
  suffices h : orientZ i j k ≠ 0 by exact Int.cast_ne_zero.mpr h
  have hijv : i.val ≠ j.val := Fin.val_ne_of_ne hij
  have hjkv : j.val ≠ k.val := Fin.val_ne_of_ne hjk
  have hikv : i.val ≠ k.val := Fin.val_ne_of_ne hik
  by_cases h1 : i.val < j.val
  · by_cases h2 : j.val < k.val
    · exact orientZ_ne_zero_ordered h1 h2
    · by_cases h3 : i.val < k.val
      · have h0 := orientZ_ne_zero_ordered h3 (by omega : k.val < j.val)
        have hrel : orientZ i j k = -orientZ i k j := by unfold orientZ; ring
        omega
      · have h0 := orientZ_ne_zero_ordered (by omega : k.val < i.val) h1
        have hrel : orientZ i j k = orientZ k i j := by unfold orientZ; ring
        omega
  · by_cases h2 : i.val < k.val
    · have h0 := orientZ_ne_zero_ordered (by omega : j.val < i.val) h2
      have hrel : orientZ i j k = -orientZ j i k := by unfold orientZ; ring
      omega
    · by_cases h3 : j.val < k.val
      · have h0 := orientZ_ne_zero_ordered h3 (by omega : k.val < i.val)
        have hrel : orientZ i j k = orientZ j k i := by unfold orientZ; ring
        omega
      · have h0 := orientZ_ne_zero_ordered (by omega : k.val < j.val) (by omega : j.val < i.val)
        have hrel : orientZ i j k = -orientZ k j i := by unfold orientZ; ring
        omega

private theorem orientZ_pos_of_bit {a b c : Fin 28}
    (hbit : (omRow a b).testBit c.val = true) : 0 < orientZ a b c := by
  unfold omRow at hbit
  have hac : a ≠ c := by
    intro h; subst h; rw [(omRow_diag_false a b).1] at hbit; exact Bool.false_ne_true hbit
  have hbc : b ≠ c := by
    intro h; subst h; rw [(omRow_diag_false a b).2] at hbit; exact Bool.false_ne_true hbit
  have hab : a ≠ b := by
    intro h; subst h
    have hz : allCount (fun t => omRowNat t t == 0) 0 28 = true := by decide
    have h0 := allCount_true hz a.val (Nat.zero_le _) a.isLt
    simp only [beq_iff_eq] at h0
    rw [h0, Nat.zero_testBit] at hbit
    exact Bool.false_ne_true hbit
  have habv : a.val ≠ b.val := Fin.val_ne_of_ne hab
  have hacv : a.val ≠ c.val := Fin.val_ne_of_ne hac
  have hbcv : b.val ≠ c.val := Fin.val_ne_of_ne hbc
  by_cases h1 : a.val < b.val
  · by_cases h2 : b.val < c.val
    · have ht := checkTripleNat_ok h1 h2
      unfold checkTripleNat at ht
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      have hpos : decide (0 < orientZNat a.val b.val c.val) = true := by
        rw [← ht.1.1.1.1.1.2]; exact hbit
      rw [orientZ_eq_nat]; exact of_decide_eq_true hpos
    · by_cases h3 : a.val < c.val
      · have ht := checkTripleNat_ok h3 (by omega : c.val < b.val)
        unfold checkTripleNat at ht
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        have hneg : decide (orientZNat a.val c.val b.val < 0) = true := by
          rw [← ht.1.2]; exact hbit
        have hlt : orientZ a c b < 0 := of_decide_eq_true hneg
        have hrel : orientZ a b c = -orientZ a c b := by unfold orientZ; ring
        omega
      · have ht := checkTripleNat_ok (by omega : c.val < a.val) h1
        unfold checkTripleNat at ht
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        have hpos : decide (0 < orientZNat c.val a.val b.val) = true := by
          rw [← ht.1.1.1.1.2]; exact hbit
        have hgt : 0 < orientZ c a b := of_decide_eq_true hpos
        have hrel : orientZ a b c = orientZ c a b := by unfold orientZ; ring
        omega
  · by_cases h2 : a.val < c.val
    · have ht := checkTripleNat_ok (by omega : b.val < a.val) h2
      unfold checkTripleNat at ht
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      have hneg : decide (orientZNat b.val a.val c.val < 0) = true := by
        rw [← ht.1.1.2]; exact hbit
      have hlt : orientZ b a c < 0 := of_decide_eq_true hneg
      have hrel : orientZ a b c = -orientZ b a c := by unfold orientZ; ring
      omega
    · by_cases h3 : b.val < c.val
      · have ht := checkTripleNat_ok h3 (by omega : c.val < a.val)
        unfold checkTripleNat at ht
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        have hpos : decide (0 < orientZNat b.val c.val a.val) = true := by
          rw [← ht.1.1.1.2]; exact hbit
        have hgt : 0 < orientZ b c a := of_decide_eq_true hpos
        have hrel : orientZ a b c = orientZ b c a := by unfold orientZ; ring
        omega
      · have ht := checkTripleNat_ok (by omega : c.val < b.val) (by omega : b.val < a.val)
        unfold checkTripleNat at ht
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        have hneg : decide (orientZNat c.val b.val a.val < 0) = true := by
          rw [← ht.2]; exact hbit
        have hlt : orientZ c b a < 0 := of_decide_eq_true hneg
        have hrel : orientZ a b c = -orientZ c b a := by unfold orientZ; ring
        omega

private theorem orient_pos_of_bit {a b c : Fin 28}
    (hbit : (omRow a b).testBit c.val = true) : 0 < orient (pts a) (pts b) (pts c) := by
  rw [orient_eq_cast]
  exact_mod_cast orientZ_pos_of_bit hbit

private theorem orient_add (p q r s : ℝ × ℝ) :
    orient p q r = orient p q s + orient q r s + orient r p s := by
  unfold orient; ring

private theorem inTri_perm {p q r s : ℝ × ℝ} (h : InTri p q r s) :
    InTri q p r s ∧ InTri p r q s ∧ InTri q r p s ∧ InTri r p q s ∧ InTri r q p s := by
  have hqp : orient q p s = -orient p q s := by unfold orient; ring
  have hrq : orient r q s = -orient q r s := by unfold orient; ring
  have hpr : orient p r s = -orient r p s := by unfold orient; ring
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨Or.inr ⟨by linarith, by linarith, by linarith⟩,
            Or.inr ⟨by linarith, by linarith, by linarith⟩,
            Or.inl ⟨h2, h3, h1⟩, Or.inl ⟨h3, h1, h2⟩,
            Or.inr ⟨by linarith, by linarith, by linarith⟩⟩
  · refine ⟨Or.inl ⟨by linarith, by linarith, by linarith⟩,
            Or.inl ⟨by linarith, by linarith, by linarith⟩,
            Or.inr ⟨h2, h3, h1⟩, Or.inr ⟨h3, h1, h2⟩,
            Or.inl ⟨by linarith, by linarith, by linarith⟩⟩

private theorem inTri_unique (p q r s : ℝ × ℝ) (h : InTri p q r s) :
    ¬ InTri p q s r ∧ ¬ InTri p s r q ∧ ¬ InTri s q r p := by
  have hadd := orient_add p q r s
  have hqsr : orient q s r = -orient q r s := by unfold orient; ring
  have hpsq : orient p s q = -orient p q s := by unfold orient; ring
  have hsrq : orient s r q = -orient q r s := by unfold orient; ring
  have hrsp : orient r s p = -orient r p s := by unfold orient; ring
  have hqrp : orient q r p = orient p q r := by unfold orient; ring
  have hrpq : orient r p q = orient p q r := by unfold orient; ring
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro (⟨_, u2, _⟩ | ⟨u1, _, _⟩) <;> linarith
    · rintro (⟨u1, _, _⟩ | ⟨_, u2, _⟩) <;> linarith
    · rintro (⟨_, _, u3⟩ | ⟨_, u2, _⟩) <;> linarith
  · refine ⟨?_, ?_, ?_⟩
    · rintro (⟨u1, _, _⟩ | ⟨_, u2, _⟩) <;> linarith
    · rintro (⟨_, u2, _⟩ | ⟨u1, _, _⟩) <;> linarith
    · rintro (⟨_, u2, _⟩ | ⟨_, _, u3⟩) <;> linarith

private def insideMaskNat (i j k : Nat) : Nat :=
  if (omRowNat i j).testBit k then
    (omRowNat i j) &&& (omRowNat j k) &&& (omRowNat k i)
  else
    (omRowNat j i) &&& (omRowNat i k) &&& (omRowNat k j)

private def insideMask (i j k : Fin 28) : Nat := insideMaskNat i.val j.val k.val

private def sumCount (f : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | lo, d + 1 => f lo + sumCount f (lo + 1) d

private theorem sumCount_eq_range (f : Nat → Nat) :
    ∀ lo d, sumCount f lo d = ∑ k ∈ Finset.range d, f (lo + k)
  | _, 0 => by simp [sumCount]
  | lo, d + 1 => by
    rw [sumCount, Finset.sum_range_succ', sumCount_eq_range f (lo + 1) d]
    simp only [Nat.add_zero]
    rw [Nat.add_comm (f lo)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; omega

private theorem sumCount_eq_fin_filter (f : Nat → Nat) (lo : Nat) (hlo : lo ≤ 28) :
    sumCount f lo (28 - lo) =
      ∑ x ∈ Finset.univ.filter (fun d : Fin 28 => lo ≤ d.val), f x.val := by
  rw [sumCount_eq_range]
  symm
  refine Finset.sum_nbij (fun d : Fin 28 => d.val - lo) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter] at hd
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    dsimp only at hab
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    refine ⟨⟨lo + k, by omega⟩, ?_, by simp⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
  · intro d hd
    rw [Finset.mem_filter] at hd
    congr 1; omega

private def pop28 (m : Nat) : Nat :=
  sumCount (fun d => if m.testBit d then 1 else 0) 0 28

private def rowCount (i : Nat) : Nat :=
  sumCount (fun j => sumCount (fun k => pop28 (insideMaskNat i j k)) (j + 1) (27 - j))
    (i + 1) (27 - i)

private def totalCount : Nat := sumCount rowCount 0 28

private theorem rowCount_0 : rowCount 0 = 1708 := by decide
private theorem rowCount_1 : rowCount 1 = 1222 := by decide
private theorem rowCount_2 : rowCount 2 = 1820 := by decide
private theorem rowCount_3 : rowCount 3 = 759 := by decide
private theorem rowCount_4 : rowCount 4 = 821 := by decide
private theorem rowCount_5 : rowCount 5 = 801 := by decide
private theorem rowCount_6 : rowCount 6 = 755 := by decide
private theorem rowCount_7 : rowCount 7 = 839 := by decide
private theorem rowCount_8 : rowCount 8 = 903 := by decide
private theorem rowCount_9 : rowCount 9 = 963 := by decide
private theorem rowCount_10 : rowCount 10 = 286 := by decide
private theorem rowCount_11 : rowCount 11 = 312 := by decide
private theorem rowCount_12 : rowCount 12 = 398 := by decide
private theorem rowCount_13 : rowCount 13 = 305 := by decide
private theorem rowCount_14 : rowCount 14 = 237 := by decide
private theorem rowCount_15 : rowCount 15 = 273 := by decide
private theorem rowCount_16 : rowCount 16 = 246 := by decide
private theorem rowCount_17 : rowCount 17 = 234 := by decide
private theorem rowCount_18 : rowCount 18 = 260 := by decide
private theorem rowCount_19 : rowCount 19 = 38 := by decide
private theorem rowCount_20 : rowCount 20 = 25 := by decide
private theorem rowCount_21 : rowCount 21 = 15 := by decide
private theorem rowCount_22 : rowCount 22 = 19 := by decide
private theorem rowCount_23 : rowCount 23 = 1 := by decide
private theorem rowCount_24 : rowCount 24 = 1 := by decide
private theorem rowCount_25 : rowCount 25 = 0 := by decide
private theorem rowCount_26 : rowCount 26 = 0 := by decide
private theorem rowCount_27 : rowCount 27 = 0 := by decide

private theorem totalCount_eq : totalCount = 13241 := by
  unfold totalCount
  simp only [sumCount, Nat.reduceAdd, Nat.add_zero,
      rowCount_0, rowCount_1, rowCount_2, rowCount_3, rowCount_4, rowCount_5,
      rowCount_6, rowCount_7, rowCount_8, rowCount_9, rowCount_10, rowCount_11,
      rowCount_12, rowCount_13, rowCount_14, rowCount_15, rowCount_16, rowCount_17,
      rowCount_18, rowCount_19, rowCount_20, rowCount_21, rowCount_22, rowCount_23,
      rowCount_24, rowCount_25, rowCount_26, rowCount_27]

private def isWit (i j k d : Fin 28) : Prop :=
  i.val < j.val ∧ j.val < k.val ∧ (insideMask i j k).testBit d.val = true

private theorem pop28_eq_card (m : Nat) :
    pop28 m = (Finset.univ.filter (fun d : Fin 28 => m.testBit d.val = true)).card := by
  unfold pop28
  rw [sumCount_eq_fin_filter _ 0 (Nat.zero_le _)]
  have hfilt : Finset.univ.filter (fun d : Fin 28 => 0 ≤ d.val) = Finset.univ := by
    ext d; simp
  rw [hfilt, Finset.card_filter]

private theorem isWit_inTri_and_distinct {i j k d : Fin 28} (h : isWit i j k d) :
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ d ≠ i ∧ d ≠ j ∧ d ≠ k ∧
    InTri (pts i) (pts j) (pts k) (pts d) := by
  rcases h with ⟨hij, hjk, hbit⟩
  have hij_ne : i ≠ j := fun heq => by subst heq; omega
  have hik_ne : i ≠ k := fun heq => by subst heq; omega
  have hjk_ne : j ≠ k := fun heq => by subst heq; omega
  unfold insideMask insideMaskNat at hbit
  cases hpos : (omRowNat i.val j.val).testBit k.val
  · simp only [hpos, Bool.false_eq_true, ↓reduceIte, Nat.testBit_and, Bool.and_eq_true] at hbit
    rcases hbit with ⟨⟨hb1, hb2⟩, hb3⟩
    have hdi : d ≠ i := by
      intro heq; subst heq; rw [(omRow_diag_false j d).2] at hb1; exact Bool.false_ne_true hb1
    have hdj : d ≠ j := by
      intro heq; subst heq; rw [(omRow_diag_false d i).1] at hb1; exact Bool.false_ne_true hb1
    have hdk : d ≠ k := by
      intro heq; subst heq; rw [(omRow_diag_false i d).2] at hb2; exact Bool.false_ne_true hb2
    have hji : InTri (pts j) (pts i) (pts k) (pts d) :=
      Or.inl ⟨orient_pos_of_bit hb1, orient_pos_of_bit hb2, orient_pos_of_bit hb3⟩
    exact ⟨hij_ne, hik_ne, hjk_ne, hdi, hdj, hdk, (inTri_perm hji).1⟩
  · simp only [hpos, ↓reduceIte, Nat.testBit_and, Bool.and_eq_true] at hbit
    rcases hbit with ⟨⟨hb1, hb2⟩, hb3⟩
    have hdi : d ≠ i := by
      intro heq; subst heq; rw [(omRow_diag_false d j).1] at hb1; exact Bool.false_ne_true hb1
    have hdj : d ≠ j := by
      intro heq; subst heq; rw [(omRow_diag_false i d).2] at hb1; exact Bool.false_ne_true hb1
    have hdk : d ≠ k := by
      intro heq; subst heq; rw [(omRow_diag_false j d).2] at hb2; exact Bool.false_ne_true hb2
    refine ⟨hij_ne, hik_ne, hjk_ne, hdi, hdj, hdk, Or.inl ⟨?_, ?_, ?_⟩⟩
    · exact orient_pos_of_bit hb1
    · exact orient_pos_of_bit hb2
    · exact orient_pos_of_bit hb3

private theorem set4_mem_powerset {i j k d : Fin 28} (h : isWit i j k d) :
    ({i, j, k, d} : Finset (Fin 28)) ∈ (Finset.univ : Finset (Fin 28)).powersetCard 4 := by
  rcases isWit_inTri_and_distinct h with ⟨hij, hik, hjk, hdi, hdj, hdk, _⟩
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ _, ?_⟩
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
  · simp [Ne.symm hdk]
  · simp [hjk, Ne.symm hdj]
  · simp [hij, hik, Ne.symm hdi]

private theorem set4_not_convex {i j k d : Fin 28} (h : isWit i j k d) :
    ¬ ConvexFour pts ({i, j, k, d} : Finset (Fin 28)) := by
  rcases isWit_inTri_and_distinct h with ⟨hij, hik, hjk, hdi, hdj, hdk, hin⟩
  intro hconv
  exact hconv.2 d (by simp) i (by simp) j (by simp) k (by simp) hdi hdj hdk hij hik hjk hin

private theorem set4_unique {i j k d i' j' k' d' : Fin 28}
    (hx : isWit i j k d) (hy : isWit i' j' k' d')
    (hxy : ({i, j, k, d} : Finset (Fin 28)) = {i', j', k', d'}) :
    i = i' ∧ j = j' ∧ k = k' ∧ d = d' := by
  rcases isWit_inTri_and_distinct hx with ⟨hij, hik, hjk, hdi, hdj, hdk, hinx⟩
  rcases isWit_inTri_and_distinct hy with ⟨hij', hik', hjk', hdi', hdj', hdk', hiny⟩
  have hd_eq : d = d' := by
    by_contra hdd'
    have hmem : d' ∈ ({i, j, k, d} : Finset (Fin 28)) := by rw [hxy]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hsub : ∀ v, v ∈ ({i', j', k'} : Finset (Fin 28)) ↔
        v ∈ ({i, j, k, d} : Finset (Fin 28)) ∧ v ≠ d' := by
      intro v
      have h1 : v ∈ ({i', j', k', d'} : Finset (Fin 28)) ↔
          v ∈ ({i, j, k, d} : Finset (Fin 28)) := by rw [← hxy]
      constructor
      · intro hv
        have hv4 : v ∈ ({i', j', k', d'} : Finset (Fin 28)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl <;> simp
        have hne : v ≠ d' := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact Ne.symm hdi'
          · exact Ne.symm hdj'
          · exact Ne.symm hdk'
        exact ⟨h1.mp hv4, hne⟩
      · rintro ⟨hv, hne⟩
        have hv4 := h1.mpr hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv4 ⊢
        rcases hv4 with rfl | rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · exact absurd rfl hne
    have h3eq : ∀ a b c : Fin 28, a ≠ b → a ≠ c → b ≠ c →
        ({i', j', k'} : Finset (Fin 28)) = {a, b, c} →
        InTri (pts a) (pts b) (pts c) (pts d') := by
      intro a b c hab hac hbc heq
      have hperm := inTri_perm hiny
      have ha : a ∈ ({i', j', k'} : Finset (Fin 28)) := by rw [heq]; simp
      have hb : b ∈ ({i', j', k'} : Finset (Fin 28)) := by rw [heq]; simp
      have hc : c ∈ ({i', j', k'} : Finset (Fin 28)) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;>
      first
      | exact hiny
      | exact hperm.1
      | exact hperm.2.1
      | exact hperm.2.2.1
      | exact hperm.2.2.2.1
      | exact hperm.2.2.2.2
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl hbc
    rcases hmem with rfl | rfl | rfl | rfl
    · have heq : ({i', j', k'} : Finset (Fin 28)) = {d, j, k} := by
        ext v; rw [hsub v]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · exact absurd rfl hne
          · right; left; rfl
          · right; right; rfl
          · left; rfl
        · rintro (rfl | rfl | rfl)
          · exact ⟨by simp, hdi⟩
          · exact ⟨by simp, Ne.symm hij⟩
          · exact ⟨by simp, Ne.symm hik⟩
      exact (inTri_unique _ _ _ _ hinx).2.2 (h3eq d j k hdj hdk hjk heq)
    · have heq : ({i', j', k'} : Finset (Fin 28)) = {i, d, k} := by
        ext v; rw [hsub v]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · left; rfl
          · exact absurd rfl hne
          · right; right; rfl
          · right; left; rfl
        · rintro (rfl | rfl | rfl)
          · exact ⟨by simp, hij⟩
          · exact ⟨by simp, hdj⟩
          · exact ⟨by simp, Ne.symm hjk⟩
      exact (inTri_unique _ _ _ _ hinx).2.1 (h3eq i d k hdi.symm hik hdk heq)
    · have heq : ({i', j', k'} : Finset (Fin 28)) = {i, j, d} := by
        ext v; rw [hsub v]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
          · left; rfl
          · right; left; rfl
          · exact absurd rfl hne
          · right; right; rfl
        · rintro (rfl | rfl | rfl)
          · exact ⟨by simp, hik⟩
          · exact ⟨by simp, hjk⟩
          · exact ⟨by simp, hdk⟩
      exact (inTri_unique _ _ _ _ hinx).1 (h3eq i j d hij hdi.symm hdj.symm heq)
    · exact hdd' rfl
  subst hd_eq
  have htri_eq : ({i, j, k} : Finset (Fin 28)) = {i', j', k'} := by
    ext v
    have hv4 : v ∈ ({i, j, k, d} : Finset (Fin 28)) ↔ v ∈ ({i', j', k', d} : Finset (Fin 28)) := by
      rw [hxy]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv4 ⊢
    constructor
    · intro hv
      have hne : v ≠ d := by
        rcases hv with rfl | rfl | rfl
        · exact Ne.symm hdi
        · exact Ne.symm hdj
        · exact Ne.symm hdk
      have hv' := hv4.mp (by rcases hv with rfl | rfl | rfl <;> simp)
      rcases hv' with rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; rfl
      · exact absurd rfl hne
    · intro hv
      have hne : v ≠ d := by
        rcases hv with rfl | rfl | rfl
        · exact Ne.symm hdi'
        · exact Ne.symm hdj'
        · exact Ne.symm hdk'
      have hv' := hv4.mpr (by rcases hv with rfl | rfl | rfl <;> simp)
      rcases hv' with rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; rfl
      · exact absurd rfl hne
  rcases hx with ⟨h1, h2, _⟩
  rcases hy with ⟨h1', h2', _⟩
  have hmem_i : i ∈ ({i', j', k'} : Finset (Fin 28)) := by rw [← htri_eq]; simp
  have hmem_j : j ∈ ({i', j', k'} : Finset (Fin 28)) := by rw [← htri_eq]; simp
  have hmem_k : k ∈ ({i', j', k'} : Finset (Fin 28)) := by rw [← htri_eq]; simp
  have hmem_i' : i' ∈ ({i, j, k} : Finset (Fin 28)) := by rw [htri_eq]; simp
  have hmem_k' : k' ∈ ({i, j, k} : Finset (Fin 28)) := by rw [htri_eq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_i hmem_j hmem_k hmem_i' hmem_k'
  have hi_eq : i = i' := by
    apply Fin.ext
    rcases hmem_i with rfl | rfl | rfl <;> rcases hmem_i' with h | h | h <;>
      first | rfl | omega
  have hk_eq : k = k' := by
    apply Fin.ext
    rcases hmem_k with rfl | rfl | rfl <;> rcases hmem_k' with h | h | h <;>
      first | rfl | omega
  subst hi_eq hk_eq
  have hj_eq : j = j' := by
    rcases hmem_j with h | h | h
    · exact absurd h hij.symm
    · exact h
    · exact absurd h hjk
  exact ⟨rfl, hj_eq, rfl, rfl⟩

private def ncTriple (i j k : Fin 28) : Finset (Finset (Fin 28)) :=
  (Finset.univ.filter (fun d : Fin 28 => (insideMask i j k).testBit d.val = true)).image
    (fun d => ({i, j, k, d} : Finset (Fin 28)))

private def ncPair (i j : Fin 28) : Finset (Finset (Fin 28)) :=
  (Finset.univ.filter (fun k : Fin 28 => j.val + 1 ≤ k.val)).biUnion (ncTriple i j)

private def ncRow (i : Fin 28) : Finset (Finset (Fin 28)) :=
  (Finset.univ.filter (fun j : Fin 28 => i.val + 1 ≤ j.val)).biUnion (ncPair i)

private def nc4Set : Finset (Finset (Fin 28)) :=
  (Finset.univ : Finset (Fin 28)).biUnion ncRow

private theorem mem_ncTriple_isWit {i j k : Fin 28} {S : Finset (Fin 28)}
    (hij : i.val < j.val) (hjk : j.val < k.val) (hS : S ∈ ncTriple i j k) :
    ∃ d : Fin 28, isWit i j k d ∧ S = {i, j, k, d} := by
  unfold ncTriple at hS
  rcases Finset.mem_image.mp hS with ⟨d, hd, rfl⟩
  rw [Finset.mem_filter] at hd
  exact ⟨d, ⟨hij, hjk, hd.2⟩, rfl⟩

private theorem mem_ncPair_isWit {i j : Fin 28} {S : Finset (Fin 28)}
    (hij : i.val < j.val) (hS : S ∈ ncPair i j) :
    ∃ k d : Fin 28, isWit i j k d ∧ S = {i, j, k, d} := by
  unfold ncPair at hS
  rcases Finset.mem_biUnion.mp hS with ⟨k, hk, hSk⟩
  rw [Finset.mem_filter] at hk
  rcases mem_ncTriple_isWit hij (by omega) hSk with ⟨d, hw, rfl⟩
  exact ⟨k, d, hw, rfl⟩

private theorem mem_ncRow_isWit {i : Fin 28} {S : Finset (Fin 28)} (hS : S ∈ ncRow i) :
    ∃ j k d : Fin 28, isWit i j k d ∧ S = {i, j, k, d} := by
  unfold ncRow at hS
  rcases Finset.mem_biUnion.mp hS with ⟨j, hj, hSj⟩
  rw [Finset.mem_filter] at hj
  rcases mem_ncPair_isWit (by omega) hSj with ⟨k, d, hw, rfl⟩
  exact ⟨j, k, d, hw, rfl⟩

private theorem mem_nc4Set_isWit {S : Finset (Fin 28)} (hS : S ∈ nc4Set) :
    ∃ i j k d : Fin 28, isWit i j k d ∧ S = {i, j, k, d} := by
  unfold nc4Set at hS
  rcases Finset.mem_biUnion.mp hS with ⟨i, _, hSi⟩
  rcases mem_ncRow_isWit hSi with ⟨j, k, d, hw, rfl⟩
  exact ⟨i, j, k, d, hw, rfl⟩

private theorem ncTriple_card {i j k : Fin 28}
    (hij : i.val < j.val) (hjk : j.val < k.val) :
    (ncTriple i j k).card = pop28 (insideMaskNat i.val j.val k.val) := by
  unfold ncTriple
  rw [Finset.card_image_of_injOn]
  · exact (pop28_eq_card _).symm
  · intro d1 hd1 d2 hd2 heq
    rw [Finset.mem_coe, Finset.mem_filter] at hd1 hd2
    exact (set4_unique ⟨hij, hjk, hd1.2⟩ ⟨hij, hjk, hd2.2⟩ heq).2.2.2

private theorem ncPair_card {i j : Fin 28} (hij : i.val < j.val) :
    (ncPair i j).card =
      sumCount (fun k => pop28 (insideMaskNat i.val j.val k)) (j.val + 1) (27 - j.val) := by
  unfold ncPair
  rw [Finset.card_biUnion]
  · have hsum : (∑ k ∈ Finset.univ.filter (fun k : Fin 28 => j.val + 1 ≤ k.val),
        (ncTriple i j k).card) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin 28 => j.val + 1 ≤ k.val),
          pop28 (insideMaskNat i.val j.val k.val) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_filter] at hk
      exact ncTriple_card hij (by omega)
    rw [hsum]
    have hsub : 28 - (j.val + 1) = 27 - j.val := by omega
    rw [← hsub]
    exact (sumCount_eq_fin_filter
      (fun k => pop28 (insideMaskNat i.val j.val k)) (j.val + 1) (by omega)).symm
  · intro k1 hk1 k2 hk2 hne
    rw [Finset.mem_coe, Finset.mem_filter] at hk1 hk2
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases mem_ncTriple_isWit hij (by omega) hS1 with ⟨d1, hw1, rfl⟩
    rcases mem_ncTriple_isWit hij (by omega) hS2 with ⟨d2, hw2, heq⟩
    exact hne (set4_unique hw1 hw2 heq).2.2.1

private theorem ncRow_card (i : Fin 28) : (ncRow i).card = rowCount i.val := by
  unfold ncRow rowCount
  rw [Finset.card_biUnion]
  · have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin 28 => i.val + 1 ≤ j.val),
        (ncPair i j).card) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin 28 => i.val + 1 ≤ j.val),
          sumCount (fun k => pop28 (insideMaskNat i.val j.val k)) (j.val + 1) (27 - j.val) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_filter] at hj
      exact ncPair_card (by omega)
    rw [hsum]
    have hsub : 28 - (i.val + 1) = 27 - i.val := by omega
    rw [← hsub]
    exact (sumCount_eq_fin_filter
      (fun j => sumCount (fun k => pop28 (insideMaskNat i.val j k)) (j + 1) (27 - j))
      (i.val + 1) (by omega)).symm
  · intro j1 hj1 j2 hj2 hne
    rw [Finset.mem_coe, Finset.mem_filter] at hj1 hj2
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases mem_ncPair_isWit (by omega) hS1 with ⟨k1, d1, hw1, rfl⟩
    rcases mem_ncPair_isWit (by omega) hS2 with ⟨k2, d2, hw2, heq⟩
    exact hne (set4_unique hw1 hw2 heq).2.1

private theorem nc4Set_card : nc4Set.card = 13241 := by
  unfold nc4Set
  rw [Finset.card_biUnion]
  · have hsum : (∑ i : Fin 28, (ncRow i).card) = ∑ i : Fin 28, rowCount i.val :=
      Finset.sum_congr rfl fun i _ => ncRow_card i
    rw [hsum, ← totalCount_eq]
    unfold totalCount
    rw [sumCount_eq_fin_filter rowCount 0 (Nat.zero_le _)]
    have hfilt : Finset.univ.filter (fun d : Fin 28 => 0 ≤ d.val) = Finset.univ := by
      ext d; simp
    rw [hfilt]
  · intro i1 _ i2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases mem_ncRow_isWit hS1 with ⟨j1, k1, d1, hw1, rfl⟩
    rcases mem_ncRow_isWit hS2 with ⟨j2, k2, d2, hw2, heq⟩
    exact hne (set4_unique hw1 hw2 heq).1

theorem BR.solution : Boundless.Problems.Curated.RectilinearCrossingK28.Upper := by
  refine ⟨pts, pts_genPos, ?_⟩
  unfold crossings
  let all4 : Finset (Finset (Fin 28)) := (Finset.univ : Finset (Fin 28)).powersetCard 4
  have hsub_all : nc4Set ⊆ all4 := by
    intro S hS
    rcases mem_nc4Set_isWit hS with ⟨i, j, k, d, hw, rfl⟩
    exact set4_mem_powerset hw
  have hsub_conv :
      {S : Finset (Fin 28) | ConvexFour pts S} ⊆ ((all4 \ nc4Set : Finset _) : Set _) := by
    intro S hS
    rw [Finset.mem_coe, Finset.mem_sdiff]
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS.1⟩, ?_⟩
    intro hmem
    rcases mem_nc4Set_isWit hmem with ⟨i, j, k, d, hw, rfl⟩
    exact set4_not_convex hw hS
  have hncard_le : {S : Finset (Fin 28) | ConvexFour pts S}.ncard ≤ (all4 \ nc4Set).card := by
    calc {S : Finset (Fin 28) | ConvexFour pts S}.ncard
        ≤ (((all4 \ nc4Set : Finset _) : Set _)).ncard :=
          Set.ncard_le_ncard hsub_conv (Finset.finite_toSet _)
      _ = (all4 \ nc4Set).card := Set.ncard_coe_finset (all4 \ nc4Set)
  have hall4_card : all4.card = 20475 := by
    unfold all4
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hsdiff_card : (all4 \ nc4Set).card = 7234 := by
    rw [Finset.card_sdiff_of_subset hsub_all, hall4_card, nc4Set_card]
  omega
