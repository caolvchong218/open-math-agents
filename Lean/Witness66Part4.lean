import Witness66Base
namespace E151Witness66
open E151Witness46
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

private theorem cap_12aaaaaaa : Cert.bounded ad 59 12 [19,37,58,33,60,54,45,25,39,16,14,64,24,57,59,55,61,46,30,22,27,31,53,48,44,36,28,65,34,21,49,35,23,18] = true := by decide +kernel

private theorem cap_12aaaaaab : Cert.bounded ad 59 11 [19,37,58,33,60,45,39,16,24,57,59,55,61,46,30,22,27,31,53,48,44,36,65,21,49,35] = true := by decide +kernel

private theorem cap_12aaaaaa : Cert.bounded ad 60 12 [42,19,37,58,33,60,54,45,25,39,16,14,64,24,57,59,55,61,46,30,22,27,31,53,48,44,36,28,65,34,21,49,35,23,18] = true := 
  combine 42 [19,37,58,33,60,54,45,25,39,16,14,64,24,57,59,55,61,46,30,22,27,31,53,48,44,36,28,65,34,21,49,35,23,18] 59 11 cap_12aaaaaaa cap_12aaaaaab

private theorem cap_12aaaaab : Cert.bounded ad 60 11 [42,19,37,58,33,60,54,45,25,39,14,24,57,59,55,61,46,30,22,27,31,53,48,36,28,65,23] = true := by decide +kernel

private theorem cap_12aaaaa : Cert.bounded ad 61 12 [29,42,19,37,58,33,60,54,45,25,39,16,14,64,24,57,59,55,61,46,30,22,27,31,53,48,44,36,28,65,34,21,49,35,23,18] = true := 
  combine 29 [42,19,37,58,33,60,54,45,25,39,16,14,64,24,57,59,55,61,46,30,22,27,31,53,48,44,36,28,65,34,21,49,35,23,18] 60 11 cap_12aaaaaa cap_12aaaaab

private theorem cap_12aaaab : Cert.bounded ad 61 11 [29,42,19,37,58,33,60,54,45,39,14,64,57,59,55,46,30,27,31,53,48,44,28,65,21,35,23] = true := by decide +kernel

private theorem cap_12aaaa : Cert.bounded ad 62 12 [41,29,42,19,37,58,33,60,54,45,25,39,16,14,64,24,57,59,55,61,46,30,22,27,31,53,48,44,36,28,65,34,21,49,35,23,18] = true := 
  combine 41 [29,42,19,37,58,33,60,54,45,25,39,16,14,64,24,57,59,55,61,46,30,22,27,31,53,48,44,36,28,65,34,21,49,35,23,18] 61 11 cap_12aaaaa cap_12aaaab

private theorem cap_12aaab : Cert.bounded ad 62 11 [41,29,42,19,37,58,33,45,25,39,24,57,55,30,22,27,31,53,48,44,36,28,65,34,21,49,35,18] = true := by decide +kernel

private theorem cap_12aaa : Cert.bounded ad 63 12 [26,41,29,42,19,37,58,33,60,54,45,25,39,16,14,64,24,57,59,55,61,46,30,22,27,31,53,48,44,36,28,65,34,21,49,35,23,18] = true := 
  combine 26 [41,29,42,19,37,58,33,60,54,45,25,39,16,14,64,24,57,59,55,61,46,30,22,27,31,53,48,44,36,28,65,34,21,49,35,23,18] 62 11 cap_12aaaa cap_12aaab

private theorem cap_12aab : Cert.bounded ad 63 11 [26,41,42,37,58,33,60,54,45,25,39,16,64,57,59,46,22,27,31,53,48,44,36,65,34,21,49,35,18] = true := by decide +kernel

private theorem cap_12aa : Cert.bounded ad 64 12 [43,26,41,29,42,19,37,58,33,60,54,45,25,39,16,14,64,24,57,59,55,61,46,30,22,27,31,53,48,44,36,28,65,34,21,49,35,23,18] = true := 
  combine 43 [26,41,29,42,19,37,58,33,60,54,45,25,39,16,14,64,24,57,59,55,61,46,30,22,27,31,53,48,44,36,28,65,34,21,49,35,23,18] 63 11 cap_12aaa cap_12aab

private theorem cap_12ab : Cert.bounded ad 64 11 [43,26,41,29,19,37,58,33,54,45,25,39,16,14,64,57,30,27,31,53,48,44,28,65,34,21,35,23,18] = true := by decide +kernel

private theorem cap_12a : Cert.bounded ad 65 12 [13,43,26,41,29,42,19,37,58,33,60,54,45,25,39,16,14,64,24,57,59,55,61,46,30,22,27,31,53,48,44,36,28,65,34,21,49,35,23,18] = true := 
  combine 13 [43,26,41,29,42,19,37,58,33,60,54,45,25,39,16,14,64,24,57,59,55,61,46,30,22,27,31,53,48,44,36,28,65,34,21,49,35,23,18] 64 11 cap_12aa cap_12ab

private theorem cap_12b : Cert.bounded ad 65 11 [13,43,26,41,29,42,19,37,58,60,54,45,25,16,14,64,57,59,46,30,22,27,31,53,48,44,34,21,18] = true := by decide +kernel

theorem cap_12 : Cert.bounded ad 66 12 (adTail 12) = true := 
  combine 15 [13,43,26,41,29,42,19,37,58,33,60,54,45,25,39,16,14,64,24,57,59,55,61,46,30,22,27,31,53,48,44,36,28,65,34,21,49,35,23,18] 65 11 cap_12a cap_12b

private theorem cap_13aaaaaa : Cert.bounded ad 60 12 [39,33,40,17,35,31,37,58,41,30,32,28,26,50,25,20,51,45,48,63,54,65,62,21,15,64,43,44,18,34,52,38,53,57] = true := by decide +kernel

private theorem cap_13aaaaab : Cert.bounded ad 60 11 [39,33,40,17,35,31,41,30,32,28,25,20,51,45,48,63,54,65,21,64,44,18,34,38,53] = true := by decide +kernel

private theorem cap_13aaaaa : Cert.bounded ad 61 12 [23,39,33,40,17,35,31,37,58,41,30,32,28,26,50,25,20,51,45,48,63,54,65,62,21,15,64,43,44,18,34,52,38,53,57] = true := 
  combine 23 [39,33,40,17,35,31,37,58,41,30,32,28,26,50,25,20,51,45,48,63,54,65,62,21,15,64,43,44,18,34,52,38,53,57] 60 11 cap_13aaaaaa cap_13aaaaab

private theorem cap_13aaaab : Cert.bounded ad 61 11 [23,39,33,40,17,31,37,58,41,30,32,28,26,50,25,51,45,48,63,54,65,62,15,38,53,57] = true := by decide +kernel

private theorem cap_13aaaa : Cert.bounded ad 62 12 [29,23,39,33,40,17,35,31,37,58,41,30,32,28,26,50,25,20,51,45,48,63,54,65,62,21,15,64,43,44,18,34,52,38,53,57] = true := 
  combine 29 [23,39,33,40,17,35,31,37,58,41,30,32,28,26,50,25,20,51,45,48,63,54,65,62,21,15,64,43,44,18,34,52,38,53,57] 61 11 cap_13aaaaa cap_13aaaab

private theorem cap_13aaab : Cert.bounded ad 62 11 [29,23,39,33,35,31,41,30,32,28,26,50,25,45,48,63,65,21,15,64,43,44,34,52,38,53,57] = true := by decide +kernel

private theorem cap_13aaa : Cert.bounded ad 63 12 [27,29,23,39,33,40,17,35,31,37,58,41,30,32,28,26,50,25,20,51,45,48,63,54,65,62,21,15,64,43,44,18,34,52,38,53,57] = true := 
  combine 27 [29,23,39,33,40,17,35,31,37,58,41,30,32,28,26,50,25,20,51,45,48,63,54,65,62,21,15,64,43,44,18,34,52,38,53,57] 62 11 cap_13aaaa cap_13aaab

private theorem cap_13aab : Cert.bounded ad 63 11 [27,29,23,39,33,40,17,31,37,41,30,32,28,26,50,25,20,45,63,54,65,62,21,15,44,34,38,57] = true := by decide +kernel

private theorem cap_13aa : Cert.bounded ad 64 12 [19,27,29,23,39,33,40,17,35,31,37,58,41,30,32,28,26,50,25,20,51,45,48,63,54,65,62,21,15,64,43,44,18,34,52,38,53,57] = true := 
  combine 19 [27,29,23,39,33,40,17,35,31,37,58,41,30,32,28,26,50,25,20,51,45,48,63,54,65,62,21,15,64,43,44,18,34,52,38,53,57] 63 11 cap_13aaa cap_13aab

private theorem cap_13ab : Cert.bounded ad 64 11 [19,27,29,23,17,31,58,41,30,32,28,50,25,20,51,45,48,63,54,62,21,15,64,44,18,34,53,57] = true := by decide +kernel

private theorem cap_13a : Cert.bounded ad 65 12 [14,19,27,29,23,39,33,40,17,35,31,37,58,41,30,32,28,26,50,25,20,51,45,48,63,54,65,62,21,15,64,43,44,18,34,52,38,53,57] = true := 
  combine 14 [19,27,29,23,39,33,40,17,35,31,37,58,41,30,32,28,26,50,25,20,51,45,48,63,54,65,62,21,15,64,43,44,18,34,52,38,53,57] 64 11 cap_13aa cap_13ab

private theorem cap_13b : Cert.bounded ad 65 11 [14,19,27,23,39,40,17,35,31,37,30,32,25,20,45,63,54,65,62,21,15,64,43,44,18,34,52,38,57] = true := by decide +kernel

theorem cap_13 : Cert.bounded ad 66 12 (adTail 13) = true := 
  combine 16 [14,19,27,29,23,39,33,40,17,35,31,37,58,41,30,32,28,26,50,25,20,51,45,48,63,54,65,62,21,15,64,43,44,18,34,52,38,53,57] 65 11 cap_13a cap_13b

private theorem cap_14aaa : Cert.bounded ad 63 12 [18,19,20,21,22,23,24,25,27,28,29,30,31,32,34,41,44,45,46,47,48,49,50,51,53,54,55,56,57,58,59,60,61,62,63,64] = true := by decide +kernel

private theorem cap_14aab : Cert.bounded ad 63 11 [18,19,20,21,22,23,24,25,28,29,30,31,32,41,44,47,50,51,53,54,55,56,58,59,61,62,63] = true := by decide +kernel

private theorem cap_14aa : Cert.bounded ad 64 12 [17,18,19,20,21,22,23,24,25,27,28,29,30,31,32,34,41,44,45,46,47,48,49,50,51,53,54,55,56,57,58,59,60,61,62,63,64] = true := 
  combine 17 [18,19,20,21,22,23,24,25,27,28,29,30,31,32,34,41,44,45,46,47,48,49,50,51,53,54,55,56,57,58,59,60,61,62,63,64] 63 11 cap_14aaa cap_14aab

private theorem cap_14ab : Cert.bounded ad 64 11 [17,18,19,20,21,22,23,24,25,27,30,31,32,34,44,45,46,47,49,54,56,57,59,60,61,62,63,64] = true := by decide +kernel

private theorem cap_14a : Cert.bounded ad 65 12 [16,17,18,19,20,21,22,23,24,25,27,28,29,30,31,32,34,41,44,45,46,47,48,49,50,51,53,54,55,56,57,58,59,60,61,62,63,64] = true := 
  combine 16 [17,18,19,20,21,22,23,24,25,27,28,29,30,31,32,34,41,44,45,46,47,48,49,50,51,53,54,55,56,57,58,59,60,61,62,63,64] 64 11 cap_14aa cap_14ab

private theorem cap_14b : Cert.bounded ad 65 11 [16,17,18,19,20,21,22,25,27,29,30,31,32,34,41,44,45,46,47,48,50,51,53,54,56,57,58,59,60,62,63,64] = true := by decide +kernel

theorem cap_14 : Cert.bounded ad 66 12 (adTail 14) = true := 
  combine 15 [16,17,18,19,20,21,22,23,24,25,27,28,29,30,31,32,34,41,44,45,46,47,48,49,50,51,53,54,55,56,57,58,59,60,61,62,63,64] 65 11 cap_14a cap_14b

private theorem cap_15a : Cert.bounded ad 65 12 [19,29,26,27,21,25,22,18,16,31,20,30,58,34,54,37,48,46,45,64,50,60,63,51,41,44,53,57,38,59,62,42,52,32,47,43,56] = true := by decide +kernel

private theorem cap_15b : Cert.bounded ad 65 11 [19,29,26,21,25,22,18,16,31,20,30,58,54,37,50,63,51,41,44,53,38,59,62,42,52,32,47,56] = true := by decide +kernel

theorem cap_15 : Cert.bounded ad 66 12 (adTail 15) = true := 
  combine 17 [19,29,26,27,21,25,22,18,16,31,20,30,58,34,54,37,48,46,45,64,50,60,63,51,41,44,53,57,38,59,62,42,52,32,47,43,56] 65 11 cap_15a cap_15b

private theorem cap_16aaa : Cert.bounded ad 63 12 [27,64,23,19,22,60,45,31,20,43,40,21,32,62,38,42,57,49,35,39,37,59,24,36,61,47,34,56,18,63,30,46,44,52,65] = true := by decide +kernel

private theorem cap_16aab : Cert.bounded ad 63 11 [27,64,23,19,22,60,45,31,20,43,40,21,32,62,38,57,49,39,37,24,36,61,47,34,18,63,30,65] = true := by decide +kernel

private theorem cap_16aa : Cert.bounded ad 64 12 [25,27,64,23,19,22,60,45,31,20,43,40,21,32,62,38,42,57,49,35,39,37,59,24,36,61,47,34,56,18,63,30,46,44,52,65] = true := 
  combine 25 [27,64,23,19,22,60,45,31,20,43,40,21,32,62,38,42,57,49,35,39,37,59,24,36,61,47,34,56,18,63,30,46,44,52,65] 63 11 cap_16aaa cap_16aab

private theorem cap_16ab : Cert.bounded ad 64 11 [25,64,23,19,60,45,31,20,43,40,62,38,57,35,39,37,59,61,34,56,18,63,30,46,44,52,65] = true := by decide +kernel

private theorem cap_16a : Cert.bounded ad 65 12 [54,25,27,64,23,19,22,60,45,31,20,43,40,21,32,62,38,42,57,49,35,39,37,59,24,36,61,47,34,56,18,63,30,46,44,52,65] = true := 
  combine 54 [25,27,64,23,19,22,60,45,31,20,43,40,21,32,62,38,42,57,49,35,39,37,59,24,36,61,47,34,56,18,63,30,46,44,52,65] 64 11 cap_16aa cap_16ab

private theorem cap_16b : Cert.bounded ad 65 11 [54,25,23,19,22,31,20,40,21,32,62,38,42,35,37,59,24,36,61,47,56,18,63,30,44,52,65] = true := by decide +kernel

theorem cap_16 : Cert.bounded ad 66 12 (adTail 16) = true := 
  combine 17 [54,25,27,64,23,19,22,60,45,31,20,43,40,21,32,62,38,42,57,49,35,39,37,59,24,36,61,47,34,56,18,63,30,46,44,52,65] 65 11 cap_16a cap_16b

private theorem cap_17aa : Cert.bounded ad 64 12 [20,21,22,23,24,25,26,28,29,30,31,32,33,35,36,37,38,40,41,42,44,47,50,51,52,53,54,55,56,58,59,61,62,63,65] = true := by decide +kernel

private theorem cap_17ab : Cert.bounded ad 64 11 [20,21,22,23,24,25,26,28,29,30,31,32,33,36,37,38,40,41,42,44,47,50,54,55,56,61,62,63,65] = true := by decide +kernel

private theorem cap_17a : Cert.bounded ad 65 12 [19,20,21,22,23,24,25,26,28,29,30,31,32,33,35,36,37,38,40,41,42,44,47,50,51,52,53,54,55,56,58,59,61,62,63,65] = true := 
  combine 19 [20,21,22,23,24,25,26,28,29,30,31,32,33,35,36,37,38,40,41,42,44,47,50,51,52,53,54,55,56,58,59,61,62,63,65] 64 11 cap_17aa cap_17ab

private theorem cap_17b : Cert.bounded ad 65 11 [20,21,22,23,24,25,26,28,30,31,35,36,37,38,40,44,47,51,52,53,54,56,58,59,61,62,63,65] = true := by decide +kernel

theorem cap_17 : Cert.bounded ad 66 12 (adTail 17) = true := 
  combine 18 [19,20,21,22,23,24,25,26,28,29,30,31,32,33,35,36,37,38,40,41,42,44,47,50,51,52,53,54,55,56,58,59,61,62,63,65] 65 11 cap_17a cap_17b

theorem cap_18 : Cert.bounded ad 66 12 (adTail 18) = true := by decide +kernel

theorem cap_19 : Cert.bounded ad 66 12 (adTail 19) = true := by decide +kernel

theorem cap_20 : Cert.bounded ad 66 12 (adTail 20) = true := by decide +kernel

theorem cap_21 : Cert.bounded ad 66 12 (adTail 21) = true := by decide +kernel

theorem cap_22 : Cert.bounded ad 66 12 (adTail 22) = true := by decide +kernel

theorem cap_23 : Cert.bounded ad 66 12 (adTail 23) = true := by decide +kernel

theorem cap_24 : Cert.bounded ad 66 12 (adTail 24) = true := by decide +kernel

theorem cap_25 : Cert.bounded ad 66 12 (adTail 25) = true := by decide +kernel

theorem cap_26 : Cert.bounded ad 66 12 (adTail 26) = true := by decide +kernel

theorem cap_27 : Cert.bounded ad 66 12 (adTail 27) = true := by decide +kernel

theorem cap_28 : Cert.bounded ad 66 12 (adTail 28) = true := by decide +kernel

theorem cap_29 : Cert.bounded ad 66 12 (adTail 29) = true := by decide +kernel

theorem cap_30 : Cert.bounded ad 66 12 (adTail 30) = true := by decide +kernel

theorem cap_31 : Cert.bounded ad 66 12 (adTail 31) = true := by decide +kernel

theorem cap_32 : Cert.bounded ad 66 12 (adTail 32) = true := by decide +kernel

theorem cap_33 : Cert.bounded ad 66 12 (adTail 33) = true := by decide +kernel

theorem cap_34 : Cert.bounded ad 66 12 (adTail 34) = true := by decide +kernel

theorem cap_35 : Cert.bounded ad 66 12 (adTail 35) = true := by decide +kernel

theorem cap_36 : Cert.bounded ad 66 12 (adTail 36) = true := by decide +kernel

theorem cap_37 : Cert.bounded ad 66 12 (adTail 37) = true := by decide +kernel

theorem cap_38 : Cert.bounded ad 66 12 (adTail 38) = true := by decide +kernel

theorem cap_39 : Cert.bounded ad 66 12 (adTail 39) = true := by decide +kernel

theorem cap_40 : Cert.bounded ad 66 12 (adTail 40) = true := by decide +kernel

theorem cap_41 : Cert.bounded ad 66 12 (adTail 41) = true := by decide +kernel

theorem cap_42 : Cert.bounded ad 66 12 (adTail 42) = true := by decide +kernel

theorem cap_43 : Cert.bounded ad 66 12 (adTail 43) = true := by decide +kernel

theorem cap_44 : Cert.bounded ad 66 12 (adTail 44) = true := by decide +kernel

theorem cap_45 : Cert.bounded ad 66 12 (adTail 45) = true := by decide +kernel

theorem cap_46 : Cert.bounded ad 66 12 (adTail 46) = true := by decide +kernel

theorem cap_47 : Cert.bounded ad 66 12 (adTail 47) = true := by decide +kernel

theorem cap_48 : Cert.bounded ad 66 12 (adTail 48) = true := by decide +kernel

theorem cap_49 : Cert.bounded ad 66 12 (adTail 49) = true := by decide +kernel

theorem cap_50 : Cert.bounded ad 66 12 (adTail 50) = true := by decide +kernel

theorem cap_51 : Cert.bounded ad 66 12 (adTail 51) = true := by decide +kernel

theorem cap_52 : Cert.bounded ad 66 12 (adTail 52) = true := by decide +kernel

theorem cap_53 : Cert.bounded ad 66 12 (adTail 53) = true := by decide +kernel

theorem cap_54 : Cert.bounded ad 66 12 (adTail 54) = true := by decide +kernel

theorem cap_55 : Cert.bounded ad 66 12 (adTail 55) = true := by decide +kernel

theorem cap_56 : Cert.bounded ad 66 12 (adTail 56) = true := by decide +kernel

theorem cap_57 : Cert.bounded ad 66 12 (adTail 57) = true := by decide +kernel

theorem cap_58 : Cert.bounded ad 66 12 (adTail 58) = true := by decide +kernel

theorem cap_59 : Cert.bounded ad 66 12 (adTail 59) = true := by decide +kernel

theorem cap_60 : Cert.bounded ad 66 12 (adTail 60) = true := by decide +kernel

theorem cap_61 : Cert.bounded ad 66 12 (adTail 61) = true := by decide +kernel

theorem cap_62 : Cert.bounded ad 66 12 (adTail 62) = true := by decide +kernel

theorem cap_63 : Cert.bounded ad 66 12 (adTail 63) = true := by decide +kernel

theorem cap_64 : Cert.bounded ad 66 12 (adTail 64) = true := by decide +kernel

theorem cap_65 : Cert.bounded ad 66 12 (adTail 65) = true := by decide +kernel

end E151Witness66
#print axioms E151Witness66.cap_65
