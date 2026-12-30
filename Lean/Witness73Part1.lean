import Witness73Base
namespace E151Witness73
open E151Witness46
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

private theorem cap_1aaaaaaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 47 13 [16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 47 12 [16,35,4,15,29,19,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,27,14,39,30,37] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 48 13 [9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 9 [16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 47 12 cap_1aaaaaaaaaaaaaaaaaaaaaaaaaa cap_1aaaaaaaaaaaaaaaaaaaaaaaaab

private theorem cap_1aaaaaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 48 12 [9,16,35,4,58,15,29,19,10,2,26,22,11,17,62,3,13,25,46,18,27,14,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 49 13 [12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 12 [9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 48 12 cap_1aaaaaaaaaaaaaaaaaaaaaaaaa cap_1aaaaaaaaaaaaaaaaaaaaaaaab

private theorem cap_1aaaaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 49 12 [12,9,35,4,15,29,19,21,10,33,2,26,20,22,11,17,3,44,18,45,27,14,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 50 13 [5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 5 [12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 49 12 cap_1aaaaaaaaaaaaaaaaaaaaaaaa cap_1aaaaaaaaaaaaaaaaaaaaaaab

private theorem cap_1aaaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 50 12 [5,12,9,16,35,4,58,29,19,21,10,33,2,26,20,22,17,62,3,44,13,25,18,45,27,14,39,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 51 13 [23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 23 [5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 50 12 cap_1aaaaaaaaaaaaaaaaaaaaaaa cap_1aaaaaaaaaaaaaaaaaaaaaab

private theorem cap_1aaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 51 12 [23,5,12,16,35,58,15,29,21,10,33,2,26,20,11,62,3,44,13,25,18,45,27,14,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 52 13 [31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 31 [23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 51 12 cap_1aaaaaaaaaaaaaaaaaaaaaa cap_1aaaaaaaaaaaaaaaaaaaaab

private theorem cap_1aaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 52 12 [31,23,5,12,9,16,4,58,29,19,21,10,2,26,20,22,11,17,62,3,13,25,46,18,45,27,14,39,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 53 13 [6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 6 [31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 52 12 cap_1aaaaaaaaaaaaaaaaaaaaa cap_1aaaaaaaaaaaaaaaaaaaab

private theorem cap_1aaaaaaaaaaaaaaaaaaaba : Cert.bounded ad 52 12 [31,23,5,12,9,16,4,58,15,29,19,21,10,33,2,26,22,11,17,3,44,13,25,46,27,14,30,55,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaaaaaabb : Cert.bounded ad 52 11 [31,23,5,12,9,16,4,58,29,19,21,10,2,26,22,11,17,3,13,25,46,27,14,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaaaaaab : Cert.bounded ad 53 12 [6,31,23,5,12,9,16,4,58,15,29,19,21,10,33,2,26,22,11,17,3,44,13,25,46,27,14,30,55,59] = true := 
  combine 6 [31,23,5,12,9,16,4,58,15,29,19,21,10,33,2,26,22,11,17,3,44,13,25,46,27,14,30,55,59] 52 11 cap_1aaaaaaaaaaaaaaaaaaaba cap_1aaaaaaaaaaaaaaaaaaabb

private theorem cap_1aaaaaaaaaaaaaaaaaaa : Cert.bounded ad 54 13 [8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 8 [6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 53 12 cap_1aaaaaaaaaaaaaaaaaaaa cap_1aaaaaaaaaaaaaaaaaaab

private theorem cap_1aaaaaaaaaaaaaaaaaab : Cert.bounded ad 54 12 [8,6,31,23,5,12,9,16,35,4,58,29,21,10,33,2,26,20,22,17,62,44,13,46,18,45,27,39,30,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaaaaa : Cert.bounded ad 55 13 [34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 34 [8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 54 12 cap_1aaaaaaaaaaaaaaaaaaa cap_1aaaaaaaaaaaaaaaaaab

private theorem cap_1aaaaaaaaaaaaaaaaab : Cert.bounded ad 55 12 [34,8,6,31,23,5,12,9,35,4,15,29,19,21,10,33,26,20,22,11,3,44,25,18,45,27,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaaaa : Cert.bounded ad 56 13 [32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 32 [34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 55 12 cap_1aaaaaaaaaaaaaaaaaa cap_1aaaaaaaaaaaaaaaaab

private theorem cap_1aaaaaaaaaaaaaaaaba : Cert.bounded ad 55 12 [34,6,31,23,5,12,9,16,35,29,19,10,33,2,26,20,11,62,3,44,13,25,46,18,45,14,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaaabb : Cert.bounded ad 55 11 [34,6,31,23,5,12,9,35,29,19,10,33,26,20,11,3,44,25,18,45,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaaab : Cert.bounded ad 56 12 [32,34,6,31,23,5,12,9,16,35,29,19,10,33,2,26,20,11,62,3,44,13,25,46,18,45,14,39,30,55,37,59] = true := 
  combine 32 [34,6,31,23,5,12,9,16,35,29,19,10,33,2,26,20,11,62,3,44,13,25,46,18,45,14,39,30,55,37,59] 55 11 cap_1aaaaaaaaaaaaaaaaba cap_1aaaaaaaaaaaaaaaabb

private theorem cap_1aaaaaaaaaaaaaaaa : Cert.bounded ad 57 13 [40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 40 [32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 56 12 cap_1aaaaaaaaaaaaaaaaa cap_1aaaaaaaaaaaaaaaab

private theorem cap_1aaaaaaaaaaaaaaabaaa : Cert.bounded ad 54 12 [8,31,23,5,12,9,16,35,4,58,15,29,10,33,2,26,22,17,62,3,44,13,25,46,14,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaabaab : Cert.bounded ad 54 11 [8,31,23,5,12,9,16,35,4,58,29,10,33,2,26,22,17,62,44,13,46,39,30,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaabaa : Cert.bounded ad 55 12 [34,8,31,23,5,12,9,16,35,4,58,15,29,10,33,2,26,22,17,62,3,44,13,25,46,14,39,30,55,37,59] = true := 
  combine 34 [8,31,23,5,12,9,16,35,4,58,15,29,10,33,2,26,22,17,62,3,44,13,25,46,14,39,30,55,37,59] 54 11 cap_1aaaaaaaaaaaaaaabaaa cap_1aaaaaaaaaaaaaaabaab

private theorem cap_1aaaaaaaaaaaaaaabab : Cert.bounded ad 55 11 [34,8,31,23,5,12,9,35,4,15,29,10,33,26,22,3,44,25,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaaba : Cert.bounded ad 56 12 [32,34,8,31,23,5,12,9,16,35,4,58,15,29,10,33,2,26,22,17,62,3,44,13,25,46,14,39,30,55,37,59] = true := 
  combine 32 [34,8,31,23,5,12,9,16,35,4,58,15,29,10,33,2,26,22,17,62,3,44,13,25,46,14,39,30,55,37,59] 55 11 cap_1aaaaaaaaaaaaaaabaa cap_1aaaaaaaaaaaaaaabab

private theorem cap_1aaaaaaaaaaaaaaabb : Cert.bounded ad 56 11 [32,34,31,23,5,12,9,16,35,29,10,33,2,26,62,3,44,13,25,46,14,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaab : Cert.bounded ad 57 12 [40,32,34,8,31,23,5,12,9,16,35,4,58,15,29,10,33,2,26,22,17,62,3,44,13,25,46,14,39,30,55,37,59] = true := 
  combine 40 [32,34,8,31,23,5,12,9,16,35,4,58,15,29,10,33,2,26,22,17,62,3,44,13,25,46,14,39,30,55,37,59] 56 11 cap_1aaaaaaaaaaaaaaaba cap_1aaaaaaaaaaaaaaabb

private theorem cap_1aaaaaaaaaaaaaaa : Cert.bounded ad 58 13 [48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 48 [40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 57 12 cap_1aaaaaaaaaaaaaaaa cap_1aaaaaaaaaaaaaaab

private theorem cap_1aaaaaaaaaaaaaabaaa : Cert.bounded ad 55 12 [34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,33,2,20,11,17,3,13,25,45,27,14,39,30,55] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaabaab : Cert.bounded ad 55 11 [34,8,6,31,23,5,12,9,35,4,15,29,19,21,33,20,11,3,25,45,27,39,30,55] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaabaa : Cert.bounded ad 56 12 [32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,33,2,20,11,17,3,13,25,45,27,14,39,30,55] = true := 
  combine 32 [34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,33,2,20,11,17,3,13,25,45,27,14,39,30,55] 55 11 cap_1aaaaaaaaaaaaaabaaa cap_1aaaaaaaaaaaaaabaab

private theorem cap_1aaaaaaaaaaaaaabab : Cert.bounded ad 56 11 [32,34,6,31,23,5,12,9,16,35,29,19,33,2,20,11,3,13,25,45,14,39,30,55] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaaba : Cert.bounded ad 57 12 [40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,33,2,20,11,17,3,13,25,45,27,14,39,30,55] = true := 
  combine 40 [32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,33,2,20,11,17,3,13,25,45,27,14,39,30,55] 56 11 cap_1aaaaaaaaaaaaaabaa cap_1aaaaaaaaaaaaaabab

private theorem cap_1aaaaaaaaaaaaaabb : Cert.bounded ad 57 11 [40,32,34,8,31,23,5,12,9,16,35,4,58,15,29,33,2,17,3,13,25,14,39,30,55] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaab : Cert.bounded ad 58 12 [48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,33,2,20,11,17,3,13,25,45,27,14,39,30,55] = true := 
  combine 48 [40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,33,2,20,11,17,3,13,25,45,27,14,39,30,55] 57 11 cap_1aaaaaaaaaaaaaaba cap_1aaaaaaaaaaaaaabb

private theorem cap_1aaaaaaaaaaaaaa : Cert.bounded ad 59 13 [7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 7 [48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 58 12 cap_1aaaaaaaaaaaaaaa cap_1aaaaaaaaaaaaaab

private theorem cap_1aaaaaaaaaaaaabaaa : Cert.bounded ad 56 12 [32,34,8,6,31,23,12,9,16,35,4,58,15,29,19,10,33,26,22,11,62,3,13,25,46,27,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaabaab : Cert.bounded ad 56 11 [32,34,6,31,23,12,9,16,35,29,19,10,33,26,11,62,3,13,25,46,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaabaa : Cert.bounded ad 57 12 [40,32,34,8,6,31,23,12,9,16,35,4,58,15,29,19,10,33,26,22,11,62,3,13,25,46,27,39,30,55,37,59] = true := 
  combine 40 [32,34,8,6,31,23,12,9,16,35,4,58,15,29,19,10,33,26,22,11,62,3,13,25,46,27,39,30,55,37,59] 56 11 cap_1aaaaaaaaaaaaabaaa cap_1aaaaaaaaaaaaabaab

private theorem cap_1aaaaaaaaaaaaabab : Cert.bounded ad 57 11 [40,32,34,8,31,23,12,9,16,35,4,58,15,29,10,33,26,22,62,3,13,25,46,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaaba : Cert.bounded ad 58 12 [48,40,32,34,8,6,31,23,12,9,16,35,4,58,15,29,19,10,33,26,22,11,62,3,13,25,46,27,39,30,55,37,59] = true := 
  combine 48 [40,32,34,8,6,31,23,12,9,16,35,4,58,15,29,19,10,33,26,22,11,62,3,13,25,46,27,39,30,55,37,59] 57 11 cap_1aaaaaaaaaaaaabaa cap_1aaaaaaaaaaaaabab

private theorem cap_1aaaaaaaaaaaaabb : Cert.bounded ad 58 11 [48,40,32,34,8,6,31,23,12,9,16,35,4,58,15,29,19,33,11,3,13,25,27,39,30,55] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaab : Cert.bounded ad 59 12 [7,48,40,32,34,8,6,31,23,12,9,16,35,4,58,15,29,19,10,33,26,22,11,62,3,13,25,46,27,39,30,55,37,59] = true := 
  combine 7 [48,40,32,34,8,6,31,23,12,9,16,35,4,58,15,29,19,10,33,26,22,11,62,3,13,25,46,27,39,30,55,37,59] 58 11 cap_1aaaaaaaaaaaaaba cap_1aaaaaaaaaaaaabb

private theorem cap_1aaaaaaaaaaaaa : Cert.bounded ad 60 13 [36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 36 [7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 59 12 cap_1aaaaaaaaaaaaaa cap_1aaaaaaaaaaaaab

private theorem cap_1aaaaaaaaaaaabaaaa : Cert.bounded ad 56 12 [32,34,8,6,31,23,5,12,35,4,58,15,19,21,10,33,2,11,62,3,44,13,25,46,18,45,14,39,30,55,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaabaaab : Cert.bounded ad 56 11 [32,34,6,31,23,5,12,35,19,10,33,2,11,62,3,44,13,25,46,18,45,14,39,30,55,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaabaaa : Cert.bounded ad 57 12 [40,32,34,8,6,31,23,5,12,35,4,58,15,19,21,10,33,2,11,62,3,44,13,25,46,18,45,14,39,30,55,59] = true := 
  combine 40 [32,34,8,6,31,23,5,12,35,4,58,15,19,21,10,33,2,11,62,3,44,13,25,46,18,45,14,39,30,55,59] 56 11 cap_1aaaaaaaaaaaabaaaa cap_1aaaaaaaaaaaabaaab

private theorem cap_1aaaaaaaaaaaabaab : Cert.bounded ad 57 11 [40,32,34,8,31,23,5,12,35,4,58,15,10,33,2,62,3,44,13,25,46,14,39,30,55,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaabaa : Cert.bounded ad 58 12 [48,40,32,34,8,6,31,23,5,12,35,4,58,15,19,21,10,33,2,11,62,3,44,13,25,46,18,45,14,39,30,55,59] = true := 
  combine 48 [40,32,34,8,6,31,23,5,12,35,4,58,15,19,21,10,33,2,11,62,3,44,13,25,46,18,45,14,39,30,55,59] 57 11 cap_1aaaaaaaaaaaabaaa cap_1aaaaaaaaaaaabaab

private theorem cap_1aaaaaaaaaaaabab : Cert.bounded ad 58 11 [48,40,32,34,8,6,31,23,5,12,35,4,58,15,19,21,33,2,11,3,13,25,45,14,39,30,55] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaaba : Cert.bounded ad 59 12 [7,48,40,32,34,8,6,31,23,5,12,35,4,58,15,19,21,10,33,2,11,62,3,44,13,25,46,18,45,14,39,30,55,59] = true := 
  combine 7 [48,40,32,34,8,6,31,23,5,12,35,4,58,15,19,21,10,33,2,11,62,3,44,13,25,46,18,45,14,39,30,55,59] 58 11 cap_1aaaaaaaaaaaabaa cap_1aaaaaaaaaaaabab

private theorem cap_1aaaaaaaaaaaabb : Cert.bounded ad 59 11 [7,48,40,32,34,8,6,31,23,12,35,4,58,15,19,10,33,11,62,3,13,25,46,39,30,55,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaab : Cert.bounded ad 60 12 [36,7,48,40,32,34,8,6,31,23,5,12,35,4,58,15,19,21,10,33,2,11,62,3,44,13,25,46,18,45,14,39,30,55,59] = true := 
  combine 36 [7,48,40,32,34,8,6,31,23,5,12,35,4,58,15,19,21,10,33,2,11,62,3,44,13,25,46,18,45,14,39,30,55,59] 59 11 cap_1aaaaaaaaaaaaba cap_1aaaaaaaaaaaabb

private theorem cap_1aaaaaaaaaaaa : Cert.bounded ad 61 13 [67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 67 [36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 60 12 cap_1aaaaaaaaaaaaa cap_1aaaaaaaaaaaab

private theorem cap_1aaaaaaaaaaabaaaa : Cert.bounded ad 57 12 [40,32,34,31,23,9,16,35,4,58,15,19,21,10,33,20,22,11,62,3,44,13,25,46,18,45,27,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaabaaab : Cert.bounded ad 57 11 [40,32,34,31,23,9,16,35,4,58,15,10,33,22,62,3,44,13,25,46,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaabaaa : Cert.bounded ad 58 12 [48,40,32,34,31,23,9,16,35,4,58,15,19,21,10,33,20,22,11,62,3,44,13,25,46,18,45,27,39,30,55,37] = true := 
  combine 48 [40,32,34,31,23,9,16,35,4,58,15,19,21,10,33,20,22,11,62,3,44,13,25,46,18,45,27,39,30,55,37] 57 11 cap_1aaaaaaaaaaabaaaa cap_1aaaaaaaaaaabaaab

private theorem cap_1aaaaaaaaaaabaab : Cert.bounded ad 58 11 [48,40,32,34,31,23,9,16,35,4,58,15,19,21,33,20,11,3,13,25,45,27,39,30,55] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaabaa : Cert.bounded ad 59 12 [7,48,40,32,34,31,23,9,16,35,4,58,15,19,21,10,33,20,22,11,62,3,44,13,25,46,18,45,27,39,30,55,37] = true := 
  combine 7 [48,40,32,34,31,23,9,16,35,4,58,15,19,21,10,33,20,22,11,62,3,44,13,25,46,18,45,27,39,30,55,37] 58 11 cap_1aaaaaaaaaaabaaa cap_1aaaaaaaaaaabaab

private theorem cap_1aaaaaaaaaaabab : Cert.bounded ad 59 11 [7,48,40,32,34,31,23,9,16,35,4,58,15,19,10,33,22,11,62,3,13,25,46,27,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaaba : Cert.bounded ad 60 12 [36,7,48,40,32,34,31,23,9,16,35,4,58,15,19,21,10,33,20,22,11,62,3,44,13,25,46,18,45,27,39,30,55,37] = true := 
  combine 36 [7,48,40,32,34,31,23,9,16,35,4,58,15,19,21,10,33,20,22,11,62,3,44,13,25,46,18,45,27,39,30,55,37] 59 11 cap_1aaaaaaaaaaabaa cap_1aaaaaaaaaaabab

private theorem cap_1aaaaaaaaaaabb : Cert.bounded ad 60 11 [36,7,48,40,32,34,31,23,35,4,58,15,19,21,10,33,11,62,3,44,13,25,46,18,45,39,30,55] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaab : Cert.bounded ad 61 12 [67,36,7,48,40,32,34,31,23,9,16,35,4,58,15,19,21,10,33,20,22,11,62,3,44,13,25,46,18,45,27,39,30,55,37] = true := 
  combine 67 [36,7,48,40,32,34,31,23,9,16,35,4,58,15,19,21,10,33,20,22,11,62,3,44,13,25,46,18,45,27,39,30,55,37] 60 11 cap_1aaaaaaaaaaaba cap_1aaaaaaaaaaabb

private theorem cap_1aaaaaaaaaaa : Cert.bounded ad 62 13 [51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 51 [67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 61 12 cap_1aaaaaaaaaaaa cap_1aaaaaaaaaaab

private theorem cap_1aaaaaaaaaabaa : Cert.bounded ad 60 12 [36,7,48,40,32,34,8,6,31,5,12,9,4,15,19,21,33,2,26,20,11,17,44,25,46,18,45,27,14,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaabab : Cert.bounded ad 60 11 [36,7,48,40,32,34,8,6,31,5,12,4,15,19,21,33,2,11,44,25,46,18,45,14,39,30,55,59] = true := by decide +kernel

private theorem cap_1aaaaaaaaaaba : Cert.bounded ad 61 12 [67,36,7,48,40,32,34,8,6,31,5,12,9,4,15,19,21,33,2,26,20,11,17,44,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 67 [36,7,48,40,32,34,8,6,31,5,12,9,4,15,19,21,33,2,26,20,11,17,44,25,46,18,45,27,14,39,30,55,37,59] 60 11 cap_1aaaaaaaaaabaa cap_1aaaaaaaaaabab

private theorem cap_1aaaaaaaaaabb : Cert.bounded ad 61 11 [67,36,7,48,40,32,34,31,9,4,15,19,21,33,20,11,44,25,46,18,45,27,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaaaaaaab : Cert.bounded ad 62 12 [51,67,36,7,48,40,32,34,8,6,31,5,12,9,4,15,19,21,33,2,26,20,11,17,44,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 51 [67,36,7,48,40,32,34,8,6,31,5,12,9,4,15,19,21,33,2,26,20,11,17,44,25,46,18,45,27,14,39,30,55,37,59] 61 11 cap_1aaaaaaaaaaba cap_1aaaaaaaaaabb

private theorem cap_1aaaaaaaaaa : Cert.bounded ad 63 13 [43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 43 [51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 62 12 cap_1aaaaaaaaaaa cap_1aaaaaaaaaab

private theorem cap_1aaaaaaaaabaaaa : Cert.bounded ad 59 12 [7,40,32,34,6,31,5,12,9,16,35,4,58,15,29,19,21,10,2,20,22,11,17,62,46,18,45,27,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaaaaaabaaab : Cert.bounded ad 59 11 [7,40,32,34,6,31,12,9,16,35,4,58,15,29,19,10,22,11,62,46,27,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaaaaaabaaa : Cert.bounded ad 60 12 [36,7,40,32,34,6,31,5,12,9,16,35,4,58,15,29,19,21,10,2,20,22,11,17,62,46,18,45,27,39,30,55,37] = true := 
  combine 36 [7,40,32,34,6,31,5,12,9,16,35,4,58,15,29,19,21,10,2,20,22,11,17,62,46,18,45,27,39,30,55,37] 59 11 cap_1aaaaaaaaabaaaa cap_1aaaaaaaaabaaab

private theorem cap_1aaaaaaaaabaab : Cert.bounded ad 60 11 [36,7,40,32,34,6,31,5,12,35,4,58,15,19,21,10,2,11,62,46,18,45,39,30,55] = true := by decide +kernel

private theorem cap_1aaaaaaaaabaa : Cert.bounded ad 61 12 [67,36,7,40,32,34,6,31,5,12,9,16,35,4,58,15,29,19,21,10,2,20,22,11,17,62,46,18,45,27,39,30,55,37] = true := 
  combine 67 [36,7,40,32,34,6,31,5,12,9,16,35,4,58,15,29,19,21,10,2,20,22,11,17,62,46,18,45,27,39,30,55,37] 60 11 cap_1aaaaaaaaabaaa cap_1aaaaaaaaabaab

private theorem cap_1aaaaaaaaabab : Cert.bounded ad 61 11 [67,36,7,40,32,34,31,9,16,35,4,58,15,19,21,10,20,22,11,62,46,18,45,27,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaaaaaaba : Cert.bounded ad 62 12 [51,67,36,7,40,32,34,6,31,5,12,9,16,35,4,58,15,29,19,21,10,2,20,22,11,17,62,46,18,45,27,39,30,55,37] = true := 
  combine 51 [67,36,7,40,32,34,6,31,5,12,9,16,35,4,58,15,29,19,21,10,2,20,22,11,17,62,46,18,45,27,39,30,55,37] 61 11 cap_1aaaaaaaaabaa cap_1aaaaaaaaabab

private theorem cap_1aaaaaaaaabb : Cert.bounded ad 62 11 [51,67,36,7,40,32,34,6,31,5,12,9,4,15,19,21,2,20,11,17,46,18,45,27,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaaaaaab : Cert.bounded ad 63 12 [43,51,67,36,7,40,32,34,6,31,5,12,9,16,35,4,58,15,29,19,21,10,2,20,22,11,17,62,46,18,45,27,39,30,55,37] = true := 
  combine 43 [51,67,36,7,40,32,34,6,31,5,12,9,16,35,4,58,15,29,19,21,10,2,20,22,11,17,62,46,18,45,27,39,30,55,37] 62 11 cap_1aaaaaaaaaba cap_1aaaaaaaaabb

private theorem cap_1aaaaaaaaa : Cert.bounded ad 64 13 [38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 38 [43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 63 12 cap_1aaaaaaaaaa cap_1aaaaaaaaab

private theorem cap_1aaaaaaaabaaaa : Cert.bounded ad 60 12 [7,48,40,34,31,5,12,9,16,35,4,58,15,19,21,33,2,20,11,17,62,44,13,25,46,18,45,27,14,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaaaaabaaab : Cert.bounded ad 60 11 [7,48,40,34,31,5,12,35,4,58,15,19,21,33,2,11,62,44,13,25,46,18,45,14,39,30,55] = true := by decide +kernel

private theorem cap_1aaaaaaaabaaa : Cert.bounded ad 61 12 [67,7,48,40,34,31,5,12,9,16,35,4,58,15,19,21,33,2,20,11,17,62,44,13,25,46,18,45,27,14,39,30,55,37] = true := 
  combine 67 [7,48,40,34,31,5,12,9,16,35,4,58,15,19,21,33,2,20,11,17,62,44,13,25,46,18,45,27,14,39,30,55,37] 60 11 cap_1aaaaaaaabaaaa cap_1aaaaaaaabaaab

private theorem cap_1aaaaaaaabaab : Cert.bounded ad 61 11 [67,7,48,40,34,31,9,16,35,4,58,15,19,21,33,20,11,62,44,13,25,46,18,45,27,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaaaaabaa : Cert.bounded ad 62 12 [51,67,7,48,40,34,31,5,12,9,16,35,4,58,15,19,21,33,2,20,11,17,62,44,13,25,46,18,45,27,14,39,30,55,37] = true := 
  combine 51 [67,7,48,40,34,31,5,12,9,16,35,4,58,15,19,21,33,2,20,11,17,62,44,13,25,46,18,45,27,14,39,30,55,37] 61 11 cap_1aaaaaaaabaaa cap_1aaaaaaaabaab

private theorem cap_1aaaaaaaabab : Cert.bounded ad 62 11 [51,67,7,48,40,34,31,5,12,9,4,15,19,21,33,2,20,11,17,44,25,46,18,45,27,14,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaaaaaba : Cert.bounded ad 63 12 [43,51,67,7,48,40,34,31,5,12,9,16,35,4,58,15,19,21,33,2,20,11,17,62,44,13,25,46,18,45,27,14,39,30,55,37] = true := 
  combine 43 [51,67,7,48,40,34,31,5,12,9,16,35,4,58,15,19,21,33,2,20,11,17,62,44,13,25,46,18,45,27,14,39,30,55,37] 62 11 cap_1aaaaaaaabaa cap_1aaaaaaaabab

private theorem cap_1aaaaaaaabb : Cert.bounded ad 63 11 [43,51,67,7,40,34,31,5,12,9,16,35,4,58,15,19,21,2,20,11,17,62,46,18,45,27,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaaaaab : Cert.bounded ad 64 12 [38,43,51,67,7,48,40,34,31,5,12,9,16,35,4,58,15,19,21,33,2,20,11,17,62,44,13,25,46,18,45,27,14,39,30,55,37] = true := 
  combine 38 [43,51,67,7,48,40,34,31,5,12,9,16,35,4,58,15,19,21,33,2,20,11,17,62,44,13,25,46,18,45,27,14,39,30,55,37] 63 11 cap_1aaaaaaaaba cap_1aaaaaaaabb

private theorem cap_1aaaaaaaa : Cert.bounded ad 65 13 [49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 49 [38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 64 12 cap_1aaaaaaaaa cap_1aaaaaaaab

private theorem cap_1aaaaaaabaaaaaa : Cert.bounded ad 59 12 [7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,62,44,46,18,45,27,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaabaaaaab : Cert.bounded ad 59 11 [7,48,32,34,8,31,23,12,35,4,58,15,29,19,10,33,22,62,46,27,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaabaaaaa : Cert.bounded ad 60 12 [36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,62,44,46,18,45,27,39,30,55,37,59] = true := 
  combine 36 [7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,62,44,46,18,45,27,39,30,55,37,59] 59 11 cap_1aaaaaaabaaaaaa cap_1aaaaaaabaaaaab

private theorem cap_1aaaaaaabaaaab : Cert.bounded ad 60 11 [36,7,48,32,34,8,31,23,5,12,35,4,58,15,19,21,10,33,2,62,44,46,18,45,39,30,55,59] = true := by decide +kernel

private theorem cap_1aaaaaaabaaaa : Cert.bounded ad 61 12 [67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,62,44,46,18,45,27,39,30,55,37,59] = true := 
  combine 67 [36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,62,44,46,18,45,27,39,30,55,37,59] 60 11 cap_1aaaaaaabaaaaa cap_1aaaaaaabaaaab

private theorem cap_1aaaaaaabaaab : Cert.bounded ad 61 11 [67,36,7,48,32,34,31,23,35,4,58,15,19,21,10,33,22,62,44,46,18,45,27,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaaaabaaa : Cert.bounded ad 62 12 [51,67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,62,44,46,18,45,27,39,30,55,37,59] = true := 
  combine 51 [67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,62,44,46,18,45,27,39,30,55,37,59] 61 11 cap_1aaaaaaabaaaa cap_1aaaaaaabaaab

private theorem cap_1aaaaaaabaab : Cert.bounded ad 62 11 [51,67,36,7,48,32,34,8,31,5,12,4,15,19,21,33,2,17,44,46,18,45,27,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaaabaa : Cert.bounded ad 63 12 [43,51,67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,62,44,46,18,45,27,39,30,55,37,59] = true := 
  combine 43 [51,67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,62,44,46,18,45,27,39,30,55,37,59] 62 11 cap_1aaaaaaabaaa cap_1aaaaaaabaab

private theorem cap_1aaaaaaabab : Cert.bounded ad 63 11 [43,51,67,36,7,32,34,31,5,12,35,4,58,15,29,19,21,10,2,22,17,62,46,18,45,27,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaaaaba : Cert.bounded ad 64 12 [38,43,51,67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,62,44,46,18,45,27,39,30,55,37,59] = true := 
  combine 38 [43,51,67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,62,44,46,18,45,27,39,30,55,37,59] 63 11 cap_1aaaaaaabaa cap_1aaaaaaabab

private theorem cap_1aaaaaaabb : Cert.bounded ad 64 11 [38,43,51,67,7,48,34,31,5,12,35,4,58,15,19,21,33,2,17,62,44,46,18,45,27,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaaaab : Cert.bounded ad 65 12 [49,38,43,51,67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,62,44,46,18,45,27,39,30,55,37,59] = true := 
  combine 49 [38,43,51,67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,62,44,46,18,45,27,39,30,55,37,59] 64 11 cap_1aaaaaaaba cap_1aaaaaaabb

private theorem cap_1aaaaaaa : Cert.bounded ad 66 13 [68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 68 [49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 65 12 cap_1aaaaaaaa cap_1aaaaaaab

private theorem cap_1aaaaaabaaaaaaa : Cert.bounded ad 59 12 [40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,62,44,13,46,18,45,27,14,39,59] = true := by decide +kernel

private theorem cap_1aaaaaabaaaaaab : Cert.bounded ad 59 11 [40,34,8,31,23,5,12,9,16,35,4,58,29,33,2,26,17,62,44,13,46,14,39,59] = true := by decide +kernel

private theorem cap_1aaaaaabaaaaaa : Cert.bounded ad 60 12 [48,40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,62,44,13,46,18,45,27,14,39,59] = true := 
  combine 48 [40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,62,44,13,46,18,45,27,14,39,59] 59 11 cap_1aaaaaabaaaaaaa cap_1aaaaaabaaaaaab

private theorem cap_1aaaaaabaaaaab : Cert.bounded ad 60 11 [48,40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,20,17,13,45,27,14,39] = true := by decide +kernel

private theorem cap_1aaaaaabaaaaa : Cert.bounded ad 61 12 [7,48,40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,62,44,13,46,18,45,27,14,39,59] = true := 
  combine 7 [48,40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,62,44,13,46,18,45,27,14,39,59] 60 11 cap_1aaaaaabaaaaaa cap_1aaaaaabaaaaab

private theorem cap_1aaaaaabaaaab : Cert.bounded ad 61 11 [7,48,40,34,8,6,31,23,5,12,35,4,58,19,21,33,2,62,44,13,46,18,45,14,39,59] = true := by decide +kernel

private theorem cap_1aaaaaabaaaa : Cert.bounded ad 62 12 [67,7,48,40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,62,44,13,46,18,45,27,14,39,59] = true := 
  combine 67 [7,48,40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,62,44,13,46,18,45,27,14,39,59] 61 11 cap_1aaaaaabaaaaa cap_1aaaaaabaaaab

private theorem cap_1aaaaaabaaab : Cert.bounded ad 62 11 [67,7,48,40,34,8,6,31,5,12,9,4,19,21,33,2,26,20,17,44,46,18,45,27,14,39,59] = true := by decide +kernel

private theorem cap_1aaaaaabaaa : Cert.bounded ad 63 12 [43,67,7,48,40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,62,44,13,46,18,45,27,14,39,59] = true := 
  combine 43 [67,7,48,40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,62,44,13,46,18,45,27,14,39,59] 62 11 cap_1aaaaaabaaaa cap_1aaaaaabaaab

private theorem cap_1aaaaaabaab : Cert.bounded ad 63 11 [43,67,7,40,34,6,31,5,12,9,16,35,4,58,29,19,21,2,20,17,62,46,18,45,27,39] = true := by decide +kernel

private theorem cap_1aaaaaabaa : Cert.bounded ad 64 12 [38,43,67,7,48,40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,62,44,13,46,18,45,27,14,39,59] = true := 
  combine 38 [43,67,7,48,40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,62,44,13,46,18,45,27,14,39,59] 63 11 cap_1aaaaaabaaa cap_1aaaaaabaab

private theorem cap_1aaaaaabab : Cert.bounded ad 64 11 [38,43,67,7,48,40,34,31,5,12,9,16,35,4,58,19,21,33,2,20,17,62,44,13,46,18,45,27,14,39] = true := by decide +kernel

private theorem cap_1aaaaaaba : Cert.bounded ad 65 12 [49,38,43,67,7,48,40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,62,44,13,46,18,45,27,14,39,59] = true := 
  combine 49 [38,43,67,7,48,40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,62,44,13,46,18,45,27,14,39,59] 64 11 cap_1aaaaaabaa cap_1aaaaaabab

private theorem cap_1aaaaaabb : Cert.bounded ad 65 11 [49,38,43,67,7,48,34,8,31,23,5,12,35,4,58,29,19,21,33,2,17,62,44,46,18,45,27,39,59] = true := by decide +kernel

private theorem cap_1aaaaaab : Cert.bounded ad 66 12 [68,49,38,43,67,7,48,40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,62,44,13,46,18,45,27,14,39,59] = true := 
  combine 68 [49,38,43,67,7,48,40,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,62,44,13,46,18,45,27,14,39,59] 65 11 cap_1aaaaaaba cap_1aaaaaabb

private theorem cap_1aaaaaa : Cert.bounded ad 67 13 [42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 42 [68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 66 12 cap_1aaaaaaa cap_1aaaaaab

private theorem cap_1aaaaabaaaaaaaa : Cert.bounded ad 59 12 [7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaabaaaaaaab : Cert.bounded ad 59 11 [7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,26,11,62,13,25,46,27,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaabaaaaaaa : Cert.bounded ad 60 12 [36,7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] = true := 
  combine 36 [7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] 59 11 cap_1aaaaabaaaaaaaa cap_1aaaaabaaaaaaab

private theorem cap_1aaaaabaaaaaab : Cert.bounded ad 60 11 [36,7,48,40,34,8,6,31,12,4,58,15,19,33,2,11,62,13,25,46,14,39,30,55,59] = true := by decide +kernel

private theorem cap_1aaaaabaaaaaa : Cert.bounded ad 61 12 [67,36,7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] = true := 
  combine 67 [36,7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] 60 11 cap_1aaaaabaaaaaaa cap_1aaaaabaaaaaab

private theorem cap_1aaaaabaaaaab : Cert.bounded ad 61 11 [67,36,7,48,40,34,31,9,16,4,58,15,19,33,11,62,13,25,46,27,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaabaaaaa : Cert.bounded ad 62 12 [51,67,36,7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] = true := 
  combine 51 [67,36,7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] 61 11 cap_1aaaaabaaaaaa cap_1aaaaabaaaaab

private theorem cap_1aaaaabaaaab : Cert.bounded ad 62 11 [51,67,36,7,48,40,34,8,6,31,12,9,4,15,19,33,2,26,11,17,25,46,27,14,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaabaaaa : Cert.bounded ad 63 12 [43,51,67,36,7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] = true := 
  combine 43 [51,67,36,7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] 62 11 cap_1aaaaabaaaaa cap_1aaaaabaaaab

private theorem cap_1aaaaabaaab : Cert.bounded ad 63 11 [43,51,67,36,7,40,34,6,31,12,9,16,4,58,15,29,19,2,11,17,62,46,27,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaabaaa : Cert.bounded ad 64 12 [38,43,51,67,36,7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] = true := 
  combine 38 [43,51,67,36,7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] 63 11 cap_1aaaaabaaaa cap_1aaaaabaaab

private theorem cap_1aaaaabaab : Cert.bounded ad 64 11 [38,43,51,67,7,48,40,34,31,12,9,16,4,58,15,19,33,2,11,17,62,13,25,46,27,14,39,30,55,37] = true := by decide +kernel

private theorem cap_1aaaaabaa : Cert.bounded ad 65 12 [49,38,43,51,67,36,7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] = true := 
  combine 49 [38,43,51,67,36,7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] 64 11 cap_1aaaaabaaa cap_1aaaaabaab

private theorem cap_1aaaaabab : Cert.bounded ad 65 11 [49,38,43,51,67,36,7,48,34,8,31,12,4,58,15,29,19,33,2,17,62,46,27,39,30,55,37,59] = true := by decide +kernel

private theorem cap_1aaaaaba : Cert.bounded ad 66 12 [68,49,38,43,51,67,36,7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] = true := 
  combine 68 [49,38,43,51,67,36,7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] 65 11 cap_1aaaaabaa cap_1aaaaabab

private theorem cap_1aaaaabb : Cert.bounded ad 66 11 [68,49,38,43,67,7,48,40,34,8,6,31,12,9,16,4,58,29,19,33,2,26,17,62,13,46,27,14,39,59] = true := by decide +kernel

private theorem cap_1aaaaab : Cert.bounded ad 67 12 [42,68,49,38,43,51,67,36,7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] = true := 
  combine 42 [68,49,38,43,51,67,36,7,48,40,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,11,17,62,13,25,46,27,14,39,30,55,37,59] 66 11 cap_1aaaaaba cap_1aaaaabb

private theorem cap_1aaaaa : Cert.bounded ad 68 13 [53,42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 53 [42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 67 12 cap_1aaaaaa cap_1aaaaab

private theorem cap_1aaaabaaaaaaaaaa : Cert.bounded ad 58 12 [32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] = true := by decide +kernel

private theorem cap_1aaaabaaaaaaaaab : Cert.bounded ad 58 11 [32,34,6,31,23,5,12,9,16,35,29,19,10,33,2,26,20,62,44,46,18,45,39,30,37,59] = true := by decide +kernel

private theorem cap_1aaaabaaaaaaaaa : Cert.bounded ad 59 12 [40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] = true := 
  combine 40 [32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] 58 11 cap_1aaaabaaaaaaaaaa cap_1aaaabaaaaaaaaab

private theorem cap_1aaaabaaaaaaaab : Cert.bounded ad 59 11 [40,32,34,31,23,5,12,9,16,35,15,29,10,33,2,26,22,17,62,44,46,39,30,37,59] = true := by decide +kernel

private theorem cap_1aaaabaaaaaaaa : Cert.bounded ad 60 12 [48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] = true := 
  combine 48 [40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] 59 11 cap_1aaaabaaaaaaaaa cap_1aaaabaaaaaaaab

private theorem cap_1aaaabaaaaaaab : Cert.bounded ad 60 11 [48,40,32,34,6,31,23,12,9,16,35,15,29,19,10,33,26,22,62,46,27,39,30,37,59] = true := by decide +kernel

private theorem cap_1aaaabaaaaaaa : Cert.bounded ad 61 12 [36,48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] = true := 
  combine 36 [48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] 60 11 cap_1aaaabaaaaaaaa cap_1aaaabaaaaaaab

private theorem cap_1aaaabaaaaaab : Cert.bounded ad 61 11 [36,48,40,32,34,31,23,9,16,35,15,19,10,33,20,22,62,44,46,18,45,27,39,30,37] = true := by decide +kernel

private theorem cap_1aaaabaaaaaa : Cert.bounded ad 62 12 [51,36,48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] = true := 
  combine 51 [36,48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] 61 11 cap_1aaaabaaaaaaa cap_1aaaabaaaaaab

private theorem cap_1aaaabaaaaab : Cert.bounded ad 62 11 [51,36,48,40,32,34,6,31,5,12,9,15,19,33,2,26,20,17,44,46,18,45,27,39,30,37,59] = true := by decide +kernel

private theorem cap_1aaaabaaaaa : Cert.bounded ad 63 12 [43,51,36,48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] = true := 
  combine 43 [51,36,48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] 62 11 cap_1aaaabaaaaaa cap_1aaaabaaaaab

private theorem cap_1aaaabaaaab : Cert.bounded ad 63 11 [43,51,36,40,32,34,6,31,5,12,9,16,35,15,29,19,10,2,20,22,17,62,46,18,45,27,39,30,37] = true := by decide +kernel

private theorem cap_1aaaabaaaa : Cert.bounded ad 64 12 [38,43,51,36,48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] = true := 
  combine 38 [43,51,36,48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] 63 11 cap_1aaaabaaaaa cap_1aaaabaaaab

private theorem cap_1aaaabaaab : Cert.bounded ad 64 11 [38,43,51,48,40,34,31,5,12,9,16,35,15,19,33,2,20,17,62,44,46,18,45,27,39,30,37] = true := by decide +kernel

private theorem cap_1aaaabaaa : Cert.bounded ad 65 12 [49,38,43,51,36,48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] = true := 
  combine 49 [38,43,51,36,48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] 64 11 cap_1aaaabaaaa cap_1aaaabaaab

private theorem cap_1aaaabaab : Cert.bounded ad 65 11 [49,38,43,51,36,48,32,34,31,23,5,12,35,15,29,19,10,33,2,22,17,62,44,46,18,45,27,39,30,37,59] = true := by decide +kernel

private theorem cap_1aaaabaa : Cert.bounded ad 66 12 [68,49,38,43,51,36,48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] = true := 
  combine 68 [49,38,43,51,36,48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] 65 11 cap_1aaaabaaa cap_1aaaabaab

private theorem cap_1aaaababa : Cert.bounded ad 65 11 [49,38,43,48,40,34,6,31,23,5,12,9,16,35,29,19,33,2,26,20,17,62,44,46,18,45,27,39,59] = true := by decide +kernel

private theorem cap_1aaaababb : Cert.bounded ad 65 10 [49,38,43,48,34,31,23,5,12,35,29,19,33,2,17,62,44,46,18,45,27,39,59] = true := by decide +kernel

private theorem cap_1aaaabab : Cert.bounded ad 66 11 [68,49,38,43,48,40,34,6,31,23,5,12,9,16,35,29,19,33,2,26,20,17,62,44,46,18,45,27,39,59] = true := 
  combine 68 [49,38,43,48,40,34,6,31,23,5,12,9,16,35,29,19,33,2,26,20,17,62,44,46,18,45,27,39,59] 65 10 cap_1aaaababa cap_1aaaababb

private theorem cap_1aaaaba : Cert.bounded ad 67 12 [42,68,49,38,43,51,36,48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] = true := 
  combine 42 [68,49,38,43,51,36,48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] 66 11 cap_1aaaabaa cap_1aaaabab

private theorem cap_1aaaabb : Cert.bounded ad 67 11 [42,68,49,38,43,51,36,48,40,34,6,31,12,9,16,15,29,19,33,2,26,17,62,46,27,39,30,37,59] = true := by decide +kernel

private theorem cap_1aaaab : Cert.bounded ad 68 12 [53,42,68,49,38,43,51,36,48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] = true := 
  combine 53 [42,68,49,38,43,51,36,48,40,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,62,44,46,18,45,27,39,30,37,59] 67 11 cap_1aaaaba cap_1aaaabb

private theorem cap_1aaaa : Cert.bounded ad 69 13 [41,53,42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 41 [53,42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 68 12 cap_1aaaaa cap_1aaaab

private theorem cap_1aaabaaaaaaaaa : Cert.bounded ad 60 12 [36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] = true := by decide +kernel

private theorem cap_1aaabaaaaaaaab : Cert.bounded ad 60 11 [36,7,48,40,32,34,8,6,31,23,12,4,58,19,21,10,33,62,44,13,25,46,18,45,14,39,59] = true := by decide +kernel

private theorem cap_1aaabaaaaaaaa : Cert.bounded ad 61 12 [67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] = true := 
  combine 67 [36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] 60 11 cap_1aaabaaaaaaaaa cap_1aaabaaaaaaaab

private theorem cap_1aaabaaaaaaab : Cert.bounded ad 61 11 [67,36,7,48,40,32,34,31,23,9,16,4,58,19,21,10,33,20,62,44,13,25,46,18,45,27,39] = true := by decide +kernel

private theorem cap_1aaabaaaaaaa : Cert.bounded ad 62 12 [51,67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] = true := 
  combine 51 [67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] 61 11 cap_1aaabaaaaaaaa cap_1aaabaaaaaaab

private theorem cap_1aaabaaaaaab : Cert.bounded ad 62 11 [51,67,36,7,48,40,32,34,8,6,31,12,9,4,19,21,33,26,20,44,25,46,18,45,27,14,39,59] = true := by decide +kernel

private theorem cap_1aaabaaaaaa : Cert.bounded ad 63 12 [43,51,67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] = true := 
  combine 43 [51,67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] 62 11 cap_1aaabaaaaaaa cap_1aaabaaaaaab

private theorem cap_1aaabaaaaab : Cert.bounded ad 63 11 [43,51,67,36,7,40,32,34,6,31,12,9,16,4,58,19,21,10,20,62,46,18,45,27,39] = true := by decide +kernel

private theorem cap_1aaabaaaaa : Cert.bounded ad 64 12 [38,43,51,67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] = true := 
  combine 38 [43,51,67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] 63 11 cap_1aaabaaaaaa cap_1aaabaaaaab

private theorem cap_1aaabaaaab : Cert.bounded ad 64 11 [38,43,51,67,7,48,40,34,31,12,9,16,4,58,19,21,33,20,62,44,13,25,46,18,45,27,14,39] = true := by decide +kernel

private theorem cap_1aaabaaaa : Cert.bounded ad 65 12 [49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] = true := 
  combine 49 [38,43,51,67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] 64 11 cap_1aaabaaaaa cap_1aaabaaaab

private theorem cap_1aaabaaab : Cert.bounded ad 65 11 [49,38,43,51,67,36,7,48,32,34,8,31,23,12,4,58,19,21,10,33,62,44,46,18,45,27,39,59] = true := by decide +kernel

private theorem cap_1aaabaaa : Cert.bounded ad 66 12 [68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] = true := 
  combine 68 [49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] 65 11 cap_1aaabaaaa cap_1aaabaaab

private theorem cap_1aaabaaba : Cert.bounded ad 65 11 [49,38,43,67,7,48,40,34,8,6,31,23,12,9,16,4,58,19,21,33,26,20,62,44,13,46,18,45,27,14,39,59] = true := by decide +kernel

private theorem cap_1aaabaabb : Cert.bounded ad 65 10 [49,38,43,67,7,48,34,8,31,23,12,4,58,19,21,33,62,44,46,18,45,27,39,59] = true := by decide +kernel

private theorem cap_1aaabaab : Cert.bounded ad 66 11 [68,49,38,43,67,7,48,40,34,8,6,31,23,12,9,16,4,58,19,21,33,26,20,62,44,13,46,18,45,27,14,39,59] = true := 
  combine 68 [49,38,43,67,7,48,40,34,8,6,31,23,12,9,16,4,58,19,21,33,26,20,62,44,13,46,18,45,27,14,39,59] 65 10 cap_1aaabaaba cap_1aaabaabb

private theorem cap_1aaabaa : Cert.bounded ad 67 12 [42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] = true := 
  combine 42 [68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] 66 11 cap_1aaabaaa cap_1aaabaab

private theorem cap_1aaababa : Cert.bounded ad 66 11 [68,49,38,43,51,67,36,7,48,40,34,8,6,31,12,9,16,4,58,19,33,26,62,13,25,46,27,14,39,59] = true := by decide +kernel

private theorem cap_1aaababb : Cert.bounded ad 66 10 [68,49,38,43,67,7,48,40,34,8,6,31,12,9,16,4,58,19,33,26,62,13,46,27,14,39,59] = true := by decide +kernel

private theorem cap_1aaabab : Cert.bounded ad 67 11 [42,68,49,38,43,51,67,36,7,48,40,34,8,6,31,12,9,16,4,58,19,33,26,62,13,25,46,27,14,39,59] = true := 
  combine 42 [68,49,38,43,51,67,36,7,48,40,34,8,6,31,12,9,16,4,58,19,33,26,62,13,25,46,27,14,39,59] 66 10 cap_1aaababa cap_1aaababb

private theorem cap_1aaaba : Cert.bounded ad 68 12 [53,42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] = true := 
  combine 53 [42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] 67 11 cap_1aaabaa cap_1aaabab

private theorem cap_1aaabba : Cert.bounded ad 67 11 [42,68,49,38,43,51,36,48,40,32,34,6,31,23,12,9,16,19,10,33,26,20,62,44,46,18,45,27,39,59] = true := by decide +kernel

private theorem cap_1aaabbb : Cert.bounded ad 67 10 [42,68,49,38,43,51,36,48,40,34,6,31,12,9,16,19,33,26,62,46,27,39,59] = true := by decide +kernel

private theorem cap_1aaabb : Cert.bounded ad 68 11 [53,42,68,49,38,43,51,36,48,40,32,34,6,31,23,12,9,16,19,10,33,26,20,62,44,46,18,45,27,39,59] = true := 
  combine 53 [42,68,49,38,43,51,36,48,40,32,34,6,31,23,12,9,16,19,10,33,26,20,62,44,46,18,45,27,39,59] 67 10 cap_1aaabba cap_1aaabbb

private theorem cap_1aaab : Cert.bounded ad 69 12 [41,53,42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] = true := 
  combine 41 [53,42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,62,44,13,25,46,18,45,27,14,39,59] 68 11 cap_1aaaba cap_1aaabb

private theorem cap_1aaa : Cert.bounded ad 70 13 [52,41,53,42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 52 [41,53,42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 69 12 cap_1aaaa cap_1aaab

private theorem cap_1aabaaaaaaaa : Cert.bounded ad 62 12 [51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] = true := by decide +kernel

private theorem cap_1aabaaaaaaab : Cert.bounded ad 62 11 [51,67,36,7,40,32,34,8,6,31,15,19,21,33,26,20,11,17,44,25,46,18,45,27,14,30,55,37,59] = true := by decide +kernel

private theorem cap_1aabaaaaaaa : Cert.bounded ad 63 12 [43,51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] = true := 
  combine 43 [51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] 62 11 cap_1aabaaaaaaaa cap_1aabaaaaaaab

private theorem cap_1aabaaaaaab : Cert.bounded ad 63 11 [43,51,67,36,7,40,32,34,6,31,16,58,15,29,19,21,20,11,17,62,46,18,45,27,30,55,37] = true := by decide +kernel

private theorem cap_1aabaaaaaa : Cert.bounded ad 64 12 [38,43,51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] = true := 
  combine 38 [43,51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] 63 11 cap_1aabaaaaaaa cap_1aabaaaaaab

private theorem cap_1aabaaaaab : Cert.bounded ad 64 11 [38,43,51,67,7,40,34,31,16,58,15,19,21,33,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37] = true := by decide +kernel

private theorem cap_1aabaaaaa : Cert.bounded ad 65 12 [49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] = true := 
  combine 49 [38,43,51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] 64 11 cap_1aabaaaaaa cap_1aabaaaaab

private theorem cap_1aabaaaab : Cert.bounded ad 65 11 [49,38,43,51,67,36,7,32,34,8,31,58,15,29,19,21,33,17,62,44,46,18,45,27,30,55,37,59] = true := by decide +kernel

private theorem cap_1aabaaaa : Cert.bounded ad 66 12 [68,49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] = true := 
  combine 68 [49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] 65 11 cap_1aabaaaaa cap_1aabaaaab

private theorem cap_1aabaaab : Cert.bounded ad 66 11 [68,49,38,43,67,7,40,34,8,6,31,16,58,29,19,21,33,26,20,17,62,44,13,46,18,45,27,14,59] = true := by decide +kernel

private theorem cap_1aabaaa : Cert.bounded ad 67 12 [42,68,49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] = true := 
  combine 42 [68,49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] 66 11 cap_1aabaaaa cap_1aabaaab

private theorem cap_1aabaab : Cert.bounded ad 67 11 [42,68,49,38,43,51,67,36,7,40,34,8,6,31,16,58,15,29,19,33,26,11,17,62,13,25,46,27,14,30,55,37,59] = true := by decide +kernel

private theorem cap_1aabaa : Cert.bounded ad 68 12 [53,42,68,49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] = true := 
  combine 53 [42,68,49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] 67 11 cap_1aabaaa cap_1aabaab

private theorem cap_1aabab : Cert.bounded ad 68 11 [53,42,68,49,38,43,51,36,40,32,34,6,31,16,15,29,19,33,26,20,17,62,44,46,18,45,27,30,37,59] = true := by decide +kernel

private theorem cap_1aaba : Cert.bounded ad 69 12 [41,53,42,68,49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] = true := 
  combine 41 [53,42,68,49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] 68 11 cap_1aabaa cap_1aabab

private theorem cap_1aabbaa : Cert.bounded ad 67 11 [42,68,49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,19,21,33,26,20,62,44,13,25,46,18,45,27,14,59] = true := by decide +kernel

private theorem cap_1aabbab : Cert.bounded ad 67 10 [42,68,49,38,43,51,67,36,7,40,34,8,6,31,16,58,19,33,26,62,13,25,46,27,14,59] = true := by decide +kernel

private theorem cap_1aabba : Cert.bounded ad 68 11 [53,42,68,49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,19,21,33,26,20,62,44,13,25,46,18,45,27,14,59] = true := 
  combine 53 [42,68,49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,19,21,33,26,20,62,44,13,25,46,18,45,27,14,59] 67 10 cap_1aabbaa cap_1aabbab

private theorem cap_1aabbb : Cert.bounded ad 68 10 [53,42,68,49,38,43,51,36,40,32,34,6,31,16,19,33,26,20,62,44,46,18,45,27,59] = true := by decide +kernel

private theorem cap_1aabb : Cert.bounded ad 69 11 [41,53,42,68,49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,19,21,33,26,20,62,44,13,25,46,18,45,27,14,59] = true := 
  combine 41 [53,42,68,49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,19,21,33,26,20,62,44,13,25,46,18,45,27,14,59] 68 10 cap_1aabba cap_1aabbb

private theorem cap_1aab : Cert.bounded ad 70 12 [52,41,53,42,68,49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] = true := 
  combine 52 [41,53,42,68,49,38,43,51,67,36,7,40,32,34,8,6,31,16,58,15,29,19,21,33,26,20,11,17,62,44,13,25,46,18,45,27,14,30,55,37,59] 69 11 cap_1aaba cap_1aabb

private theorem cap_1aa : Cert.bounded ad 71 13 [56,52,41,53,42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 56 [52,41,53,42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 70 12 cap_1aaa cap_1aab

private theorem cap_1abaaaaaaaaaaaaaa : Cert.bounded ad 57 12 [32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] = true := by decide +kernel

private theorem cap_1abaaaaaaaaaaaaab : Cert.bounded ad 57 11 [32,34,8,31,23,5,12,9,16,35,4,58,15,29,10,33,2,26,22,17,44,46,30] = true := by decide +kernel

private theorem cap_1abaaaaaaaaaaaaa : Cert.bounded ad 58 12 [48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 48 [32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] 57 11 cap_1abaaaaaaaaaaaaaa cap_1abaaaaaaaaaaaaab

private theorem cap_1abaaaaaaaaaaaab : Cert.bounded ad 58 11 [48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,33,2,20,17,27,30] = true := by decide +kernel

private theorem cap_1abaaaaaaaaaaaa : Cert.bounded ad 59 12 [7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 7 [48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] 58 11 cap_1abaaaaaaaaaaaaa cap_1abaaaaaaaaaaaab

private theorem cap_1abaaaaaaaaaaab : Cert.bounded ad 59 11 [7,48,32,34,8,6,31,23,12,9,16,35,4,58,15,29,19,10,33,26,22,46,27,30] = true := by decide +kernel

private theorem cap_1abaaaaaaaaaaa : Cert.bounded ad 60 12 [36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 36 [7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] 59 11 cap_1abaaaaaaaaaaaa cap_1abaaaaaaaaaaab

private theorem cap_1abaaaaaaaaaab : Cert.bounded ad 60 11 [36,7,48,32,34,8,6,31,23,5,12,35,4,58,15,19,21,10,33,2,44,46,18,30] = true := by decide +kernel

private theorem cap_1abaaaaaaaaaa : Cert.bounded ad 61 12 [67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 67 [36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] 60 11 cap_1abaaaaaaaaaaa cap_1abaaaaaaaaaab

private theorem cap_1abaaaaaaaaab : Cert.bounded ad 61 11 [67,36,7,48,32,34,31,23,9,16,35,4,58,15,19,21,10,33,20,22,44,46,18,27,30] = true := by decide +kernel

private theorem cap_1abaaaaaaaaa : Cert.bounded ad 62 12 [51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 51 [67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] 61 11 cap_1abaaaaaaaaaa cap_1abaaaaaaaaab

private theorem cap_1abaaaaaaaab : Cert.bounded ad 62 11 [51,67,36,7,48,32,34,8,6,31,5,12,9,4,15,19,21,33,2,26,20,17,44,46,18,27,30] = true := by decide +kernel

private theorem cap_1abaaaaaaaa : Cert.bounded ad 63 12 [43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 43 [51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] 62 11 cap_1abaaaaaaaaa cap_1abaaaaaaaab

private theorem cap_1abaaaaaaab : Cert.bounded ad 63 11 [43,51,67,36,7,32,34,6,31,5,12,9,16,35,4,58,15,29,19,21,10,2,20,22,17,46,18,27,30] = true := by decide +kernel

private theorem cap_1abaaaaaaa : Cert.bounded ad 64 12 [38,43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 38 [43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] 63 11 cap_1abaaaaaaaa cap_1abaaaaaaab

private theorem cap_1abaaaaaab : Cert.bounded ad 64 11 [38,43,51,67,7,48,34,31,5,12,9,16,35,4,58,15,19,21,33,2,20,17,44,46,18,27,30] = true := by decide +kernel

private theorem cap_1abaaaaaa : Cert.bounded ad 65 12 [49,38,43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 49 [38,43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] 64 11 cap_1abaaaaaaa cap_1abaaaaaab

private theorem cap_1abaaaaabaaaa : Cert.bounded ad 61 11 [67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,44,46,18,27,30] = true := by decide +kernel

private theorem cap_1abaaaaabaaab : Cert.bounded ad 61 10 [67,36,7,48,32,34,31,23,35,4,58,15,19,21,10,33,22,44,46,18,27,30] = true := by decide +kernel

private theorem cap_1abaaaaabaaa : Cert.bounded ad 62 11 [51,67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,44,46,18,27,30] = true := 
  combine 51 [67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,44,46,18,27,30] 61 10 cap_1abaaaaabaaaa cap_1abaaaaabaaab

private theorem cap_1abaaaaabaab : Cert.bounded ad 62 10 [51,67,36,7,48,32,34,8,31,5,12,4,15,19,21,33,2,17,44,46,18,27,30] = true := by decide +kernel

private theorem cap_1abaaaaabaa : Cert.bounded ad 63 11 [43,51,67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,44,46,18,27,30] = true := 
  combine 43 [51,67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,44,46,18,27,30] 62 10 cap_1abaaaaabaaa cap_1abaaaaabaab

private theorem cap_1abaaaaabab : Cert.bounded ad 63 10 [43,51,67,36,7,32,34,31,5,12,35,4,58,15,29,19,21,10,2,22,17,46,18,27,30] = true := by decide +kernel

private theorem cap_1abaaaaaba : Cert.bounded ad 64 11 [38,43,51,67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,44,46,18,27,30] = true := 
  combine 38 [43,51,67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,44,46,18,27,30] 63 10 cap_1abaaaaabaa cap_1abaaaaabab

private theorem cap_1abaaaaabb : Cert.bounded ad 64 10 [38,43,51,67,7,48,34,31,5,12,35,4,58,15,19,21,33,2,17,44,46,18,27,30] = true := by decide +kernel

private theorem cap_1abaaaaab : Cert.bounded ad 65 11 [49,38,43,51,67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,44,46,18,27,30] = true := 
  combine 49 [38,43,51,67,36,7,48,32,34,8,31,23,5,12,35,4,58,15,29,19,21,10,33,2,22,17,44,46,18,27,30] 64 10 cap_1abaaaaaba cap_1abaaaaabb

private theorem cap_1abaaaaa : Cert.bounded ad 66 12 [68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 68 [49,38,43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] 65 11 cap_1abaaaaaa cap_1abaaaaab

private theorem cap_1abaaaabaa : Cert.bounded ad 64 11 [38,43,67,7,48,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,44,46,18,27] = true := by decide +kernel

private theorem cap_1abaaaabab : Cert.bounded ad 64 10 [38,43,67,7,48,34,31,5,12,9,16,35,4,58,19,21,33,2,20,17,44,46,18,27] = true := by decide +kernel

private theorem cap_1abaaaaba : Cert.bounded ad 65 11 [49,38,43,67,7,48,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,44,46,18,27] = true := 
  combine 49 [38,43,67,7,48,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,44,46,18,27] 64 10 cap_1abaaaabaa cap_1abaaaabab

private theorem cap_1abaaaabb : Cert.bounded ad 65 10 [49,38,43,67,7,48,34,8,31,23,5,12,35,4,58,29,19,21,33,2,17,44,46,18,27] = true := by decide +kernel

private theorem cap_1abaaaab : Cert.bounded ad 66 11 [68,49,38,43,67,7,48,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,44,46,18,27] = true := 
  combine 68 [49,38,43,67,7,48,34,8,6,31,23,5,12,9,16,35,4,58,29,19,21,33,2,26,20,17,44,46,18,27] 65 10 cap_1abaaaaba cap_1abaaaabb

private theorem cap_1abaaaa : Cert.bounded ad 67 12 [42,68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 42 [68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] 66 11 cap_1abaaaaa cap_1abaaaab

private theorem cap_1abaaaba : Cert.bounded ad 66 11 [68,49,38,43,51,67,36,7,48,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,17,46,27,30] = true := by decide +kernel

private theorem cap_1abaaabb : Cert.bounded ad 66 10 [68,49,38,43,67,7,48,34,8,6,31,12,9,16,4,58,29,19,33,2,26,17,46,27] = true := by decide +kernel

private theorem cap_1abaaab : Cert.bounded ad 67 11 [42,68,49,38,43,51,67,36,7,48,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,17,46,27,30] = true := 
  combine 42 [68,49,38,43,51,67,36,7,48,34,8,6,31,12,9,16,4,58,15,29,19,33,2,26,17,46,27,30] 66 10 cap_1abaaaba cap_1abaaabb

private theorem cap_1abaaa : Cert.bounded ad 68 12 [53,42,68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 53 [42,68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] 67 11 cap_1abaaaa cap_1abaaab

private theorem cap_1abaabaaaaa : Cert.bounded ad 63 11 [43,51,36,48,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,44,46,18,27,30] = true := by decide +kernel

private theorem cap_1abaabaaaab : Cert.bounded ad 63 10 [43,51,36,32,34,6,31,5,12,9,16,35,15,29,19,10,2,20,22,17,46,18,27,30] = true := by decide +kernel

private theorem cap_1abaabaaaa : Cert.bounded ad 64 11 [38,43,51,36,48,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 38 [43,51,36,48,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,44,46,18,27,30] 63 10 cap_1abaabaaaaa cap_1abaabaaaab

private theorem cap_1abaabaaab : Cert.bounded ad 64 10 [38,43,51,48,34,31,5,12,9,16,35,15,19,33,2,20,17,44,46,18,27,30] = true := by decide +kernel

private theorem cap_1abaabaaa : Cert.bounded ad 65 11 [49,38,43,51,36,48,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 49 [38,43,51,36,48,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,44,46,18,27,30] 64 10 cap_1abaabaaaa cap_1abaabaaab

private theorem cap_1abaabaab : Cert.bounded ad 65 10 [49,38,43,51,36,48,32,34,31,23,5,12,35,15,29,19,10,33,2,22,17,44,46,18,27,30] = true := by decide +kernel

private theorem cap_1abaabaa : Cert.bounded ad 66 11 [68,49,38,43,51,36,48,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 68 [49,38,43,51,36,48,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,44,46,18,27,30] 65 10 cap_1abaabaaa cap_1abaabaab

private theorem cap_1abaabab : Cert.bounded ad 66 10 [68,49,38,43,48,34,6,31,23,5,12,9,16,35,29,19,33,2,26,20,17,44,46,18,27] = true := by decide +kernel

private theorem cap_1abaaba : Cert.bounded ad 67 11 [42,68,49,38,43,51,36,48,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 42 [68,49,38,43,51,36,48,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,44,46,18,27,30] 66 10 cap_1abaabaa cap_1abaabab

private theorem cap_1abaabb : Cert.bounded ad 67 10 [42,68,49,38,43,51,36,48,34,6,31,12,9,16,15,29,19,33,2,26,17,46,27,30] = true := by decide +kernel

private theorem cap_1abaab : Cert.bounded ad 68 11 [53,42,68,49,38,43,51,36,48,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 53 [42,68,49,38,43,51,36,48,32,34,6,31,23,5,12,9,16,35,15,29,19,10,33,2,26,20,22,17,44,46,18,27,30] 67 10 cap_1abaaba cap_1abaabb

private theorem cap_1abaa : Cert.bounded ad 69 12 [41,53,42,68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 41 [53,42,68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] 68 11 cap_1abaaa cap_1abaab

private theorem cap_1ababaaa : Cert.bounded ad 66 11 [68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,44,46,18,27] = true := by decide +kernel

private theorem cap_1ababaab : Cert.bounded ad 66 10 [68,49,38,43,67,7,48,34,8,6,31,23,12,9,16,4,58,19,21,33,26,20,44,46,18,27] = true := by decide +kernel

private theorem cap_1ababaa : Cert.bounded ad 67 11 [42,68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,44,46,18,27] = true := 
  combine 42 [68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,44,46,18,27] 66 10 cap_1ababaaa cap_1ababaab

private theorem cap_1ababab : Cert.bounded ad 67 10 [42,68,49,38,43,51,67,36,7,48,34,8,6,31,12,9,16,4,58,19,33,26,46,27] = true := by decide +kernel

private theorem cap_1ababa : Cert.bounded ad 68 11 [53,42,68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,44,46,18,27] = true := 
  combine 53 [42,68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,44,46,18,27] 67 10 cap_1ababaa cap_1ababab

private theorem cap_1ababb : Cert.bounded ad 68 10 [53,42,68,49,38,43,51,36,48,32,34,6,31,23,12,9,16,19,10,33,26,20,44,46,18,27] = true := by decide +kernel

private theorem cap_1abab : Cert.bounded ad 69 11 [41,53,42,68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,44,46,18,27] = true := 
  combine 41 [53,42,68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,12,9,16,4,58,19,21,10,33,26,20,44,46,18,27] 68 10 cap_1ababa cap_1ababb

private theorem cap_1aba : Cert.bounded ad 70 12 [52,41,53,42,68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 52 [41,53,42,68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] 69 11 cap_1abaa cap_1abab

private theorem cap_1abbaa : Cert.bounded ad 68 11 [53,42,68,49,38,43,51,67,36,7,32,34,8,6,31,16,58,15,29,19,21,33,26,20,17,44,46,18,27,30] = true := by decide +kernel

private theorem cap_1abbab : Cert.bounded ad 68 10 [53,42,68,49,38,43,51,36,32,34,6,31,16,15,29,19,33,26,20,17,44,46,18,27,30] = true := by decide +kernel

private theorem cap_1abba : Cert.bounded ad 69 11 [41,53,42,68,49,38,43,51,67,36,7,32,34,8,6,31,16,58,15,29,19,21,33,26,20,17,44,46,18,27,30] = true := 
  combine 41 [53,42,68,49,38,43,51,67,36,7,32,34,8,6,31,16,58,15,29,19,21,33,26,20,17,44,46,18,27,30] 68 10 cap_1abbaa cap_1abbab

private theorem cap_1abbb : Cert.bounded ad 69 10 [41,53,42,68,49,38,43,51,67,36,7,32,34,8,6,31,16,58,19,21,33,26,20,44,46,18,27] = true := by decide +kernel

private theorem cap_1abb : Cert.bounded ad 70 11 [52,41,53,42,68,49,38,43,51,67,36,7,32,34,8,6,31,16,58,15,29,19,21,33,26,20,17,44,46,18,27,30] = true := 
  combine 52 [41,53,42,68,49,38,43,51,67,36,7,32,34,8,6,31,16,58,15,29,19,21,33,26,20,17,44,46,18,27,30] 69 10 cap_1abba cap_1abbb

private theorem cap_1ab : Cert.bounded ad 71 12 [56,52,41,53,42,68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] = true := 
  combine 56 [52,41,53,42,68,49,38,43,51,67,36,7,48,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,17,44,46,18,27,30] 70 11 cap_1aba cap_1abb

private theorem cap_1a : Cert.bounded ad 72 13 [28,56,52,41,53,42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] = true := 
  combine 28 [56,52,41,53,42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 71 12 cap_1aa cap_1ab

private theorem cap_1baaaaaaaaaaaaaaa : Cert.bounded ad 57 12 [32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := by decide +kernel

private theorem cap_1baaaaaaaaaaaaaab : Cert.bounded ad 57 11 [32,6,31,23,5,12,16,35,29,19,10,2,26,20,11,62,3,25,18,45,14,55,37,59] = true := by decide +kernel

private theorem cap_1baaaaaaaaaaaaaa : Cert.bounded ad 58 12 [40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := 
  combine 40 [32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] 57 11 cap_1baaaaaaaaaaaaaaa cap_1baaaaaaaaaaaaaab

private theorem cap_1baaaaaaaaaaaaab : Cert.bounded ad 58 11 [40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,2,20,11,3,25,45,27,14,55] = true := by decide +kernel

private theorem cap_1baaaaaaaaaaaaa : Cert.bounded ad 59 12 [7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := 
  combine 7 [40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] 58 11 cap_1baaaaaaaaaaaaaa cap_1baaaaaaaaaaaaab

private theorem cap_1baaaaaaaaaaaab : Cert.bounded ad 59 11 [7,40,32,8,6,31,23,12,16,35,58,15,29,19,10,26,11,62,3,25,27,55,37,59] = true := by decide +kernel

private theorem cap_1baaaaaaaaaaaa : Cert.bounded ad 60 12 [36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := 
  combine 36 [7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] 59 11 cap_1baaaaaaaaaaaaa cap_1baaaaaaaaaaaab

private theorem cap_1baaaaaaaaaaab : Cert.bounded ad 60 11 [36,7,40,32,8,6,31,23,5,12,35,58,15,19,21,10,2,11,62,3,25,18,45,14,55,59] = true := by decide +kernel

private theorem cap_1baaaaaaaaaaa : Cert.bounded ad 61 12 [67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := 
  combine 67 [36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] 60 11 cap_1baaaaaaaaaaaa cap_1baaaaaaaaaaab

private theorem cap_1baaaaaaaaaab : Cert.bounded ad 61 11 [67,36,7,40,32,31,23,16,35,58,15,19,21,10,20,11,62,3,25,18,45,27,55,37] = true := by decide +kernel

private theorem cap_1baaaaaaaaaa : Cert.bounded ad 62 12 [51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := 
  combine 51 [67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] 61 11 cap_1baaaaaaaaaaa cap_1baaaaaaaaaab

private theorem cap_1baaaaaaaaab : Cert.bounded ad 62 11 [51,67,36,7,40,32,8,6,31,5,12,15,19,21,2,26,20,11,25,18,45,27,14,55,37,59] = true := by decide +kernel

private theorem cap_1baaaaaaaaa : Cert.bounded ad 63 12 [43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := 
  combine 43 [51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] 62 11 cap_1baaaaaaaaaa cap_1baaaaaaaaab

private theorem cap_1baaaaaaaab : Cert.bounded ad 63 11 [43,51,67,36,7,40,32,6,31,5,12,16,35,58,15,29,19,21,10,2,20,11,62,18,45,27,55,37] = true := by decide +kernel

private theorem cap_1baaaaaaaa : Cert.bounded ad 64 12 [38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := 
  combine 38 [43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] 63 11 cap_1baaaaaaaaa cap_1baaaaaaaab

private theorem cap_1baaaaaaab : Cert.bounded ad 64 11 [38,43,51,67,7,40,31,5,12,16,35,58,15,19,21,2,20,11,62,25,18,45,27,14,55,37] = true := by decide +kernel

private theorem cap_1baaaaaaa : Cert.bounded ad 65 12 [49,38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := 
  combine 49 [38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] 64 11 cap_1baaaaaaaa cap_1baaaaaaab

private theorem cap_1baaaaaab : Cert.bounded ad 65 11 [49,38,43,51,67,36,7,32,8,31,23,5,12,35,58,15,29,19,21,10,2,62,18,45,27,55,37,59] = true := by decide +kernel

private theorem cap_1baaaaaa : Cert.bounded ad 66 12 [68,49,38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := 
  combine 68 [49,38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] 65 11 cap_1baaaaaaa cap_1baaaaaab

private theorem cap_1baaaaab : Cert.bounded ad 66 11 [68,49,38,43,67,7,40,8,6,31,23,5,12,16,35,58,29,19,21,2,26,20,62,18,45,27,14,59] = true := by decide +kernel

private theorem cap_1baaaaa : Cert.bounded ad 67 12 [42,68,49,38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := 
  combine 42 [68,49,38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] 66 11 cap_1baaaaaa cap_1baaaaab

private theorem cap_1baaaab : Cert.bounded ad 67 11 [42,68,49,38,43,51,67,36,7,40,8,6,31,12,16,58,15,29,19,2,26,11,62,25,27,14,55,37,59] = true := by decide +kernel

private theorem cap_1baaaa : Cert.bounded ad 68 12 [53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := 
  combine 53 [42,68,49,38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] 67 11 cap_1baaaaa cap_1baaaab

private theorem cap_1baaab : Cert.bounded ad 68 11 [53,42,68,49,38,43,51,36,40,32,6,31,23,5,12,16,35,15,29,19,10,2,26,20,62,18,45,27,37,59] = true := by decide +kernel

private theorem cap_1baaa : Cert.bounded ad 69 12 [41,53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := 
  combine 41 [53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] 68 11 cap_1baaaa cap_1baaab

private theorem cap_1baab : Cert.bounded ad 69 11 [41,53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,23,12,16,58,19,21,10,26,20,62,25,18,45,27,14,59] = true := by decide +kernel

private theorem cap_1baa : Cert.bounded ad 70 12 [52,41,53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := 
  combine 52 [41,53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] 69 11 cap_1baaa cap_1baab

private theorem cap_1babaaa : Cert.bounded ad 67 11 [42,68,49,38,43,51,67,36,7,40,32,8,6,31,16,58,15,29,19,21,26,20,11,62,25,18,45,27,14,55,37,59] = true := by decide +kernel

private theorem cap_1babaab : Cert.bounded ad 67 10 [42,68,49,38,43,51,67,36,7,40,8,6,31,16,58,15,29,19,26,11,62,25,27,14,55,37,59] = true := by decide +kernel

private theorem cap_1babaa : Cert.bounded ad 68 11 [53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,16,58,15,29,19,21,26,20,11,62,25,18,45,27,14,55,37,59] = true := 
  combine 53 [42,68,49,38,43,51,67,36,7,40,32,8,6,31,16,58,15,29,19,21,26,20,11,62,25,18,45,27,14,55,37,59] 67 10 cap_1babaaa cap_1babaab

private theorem cap_1babab : Cert.bounded ad 68 10 [53,42,68,49,38,43,51,36,40,32,6,31,16,15,29,19,26,20,62,18,45,27,37,59] = true := by decide +kernel

private theorem cap_1baba : Cert.bounded ad 69 11 [41,53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,16,58,15,29,19,21,26,20,11,62,25,18,45,27,14,55,37,59] = true := 
  combine 41 [53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,16,58,15,29,19,21,26,20,11,62,25,18,45,27,14,55,37,59] 68 10 cap_1babaa cap_1babab

private theorem cap_1babb : Cert.bounded ad 69 10 [41,53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,16,58,19,21,26,20,62,25,18,45,27,14,59] = true := by decide +kernel

private theorem cap_1bab : Cert.bounded ad 70 11 [52,41,53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,16,58,15,29,19,21,26,20,11,62,25,18,45,27,14,55,37,59] = true := 
  combine 52 [41,53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,16,58,15,29,19,21,26,20,11,62,25,18,45,27,14,55,37,59] 69 10 cap_1baba cap_1babb

private theorem cap_1ba : Cert.bounded ad 71 12 [56,52,41,53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := 
  combine 56 [52,41,53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] 70 11 cap_1baa cap_1bab

private theorem cap_1bbaa : Cert.bounded ad 69 11 [41,53,42,68,49,38,43,51,67,36,7,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,18,27] = true := by decide +kernel

private theorem cap_1bbab : Cert.bounded ad 69 10 [41,53,42,68,49,38,43,51,67,36,7,32,8,6,31,23,12,16,58,19,21,10,26,20,18,27] = true := by decide +kernel

private theorem cap_1bba : Cert.bounded ad 70 11 [52,41,53,42,68,49,38,43,51,67,36,7,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,18,27] = true := 
  combine 52 [41,53,42,68,49,38,43,51,67,36,7,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,18,27] 69 10 cap_1bbaa cap_1bbab

private theorem cap_1bbb : Cert.bounded ad 70 10 [52,41,53,42,68,49,38,43,51,67,36,7,32,8,6,31,16,58,15,29,19,21,26,20,18,27] = true := by decide +kernel

private theorem cap_1bb : Cert.bounded ad 71 11 [56,52,41,53,42,68,49,38,43,51,67,36,7,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,18,27] = true := 
  combine 56 [52,41,53,42,68,49,38,43,51,67,36,7,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,18,27] 70 10 cap_1bba cap_1bbb

private theorem cap_1b : Cert.bounded ad 72 12 [28,56,52,41,53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] = true := 
  combine 28 [56,52,41,53,42,68,49,38,43,51,67,36,7,40,32,8,6,31,23,5,12,16,35,58,15,29,19,21,10,2,26,20,11,62,3,25,18,45,27,14,55,37,59] 71 11 cap_1ba cap_1bb

theorem cap_1 : Cert.bounded ad 73 13 (adTail 1) = true := 
  combine 64 [28,56,52,41,53,42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59] 72 12 cap_1a cap_1b

end E151Witness73
#print axioms E151Witness73.cap_1
