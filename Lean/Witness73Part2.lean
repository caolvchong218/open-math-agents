import Witness73Base
namespace E151Witness73
open E151Witness46
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

private theorem cap_2aaaaaaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 47 13 [14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 47 12 [14,17,37,47,29,19,40,5,22,70,71,61,69,59,23,48,3,63,33,62,54,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 48 13 [26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 26 [14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 47 12 cap_2aaaaaaaaaaaaaaaaaaaaaaaaaa cap_2aaaaaaaaaaaaaaaaaaaaaaaaab

private theorem cap_2aaaaaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 48 12 [26,14,17,29,19,40,5,68,45,70,71,61,69,59,23,48,63,67,33,62,58,54,35,39,44] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 49 13 [42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 42 [26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 48 12 cap_2aaaaaaaaaaaaaaaaaaaaaaaaa cap_2aaaaaaaaaaaaaaaaaaaaaaaab

private theorem cap_2aaaaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 49 12 [42,26,14,17,37,47,19,40,22,68,45,70,71,69,59,55,48,63,67,33,62,58,54,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 50 13 [46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 46 [42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 49 12 cap_2aaaaaaaaaaaaaaaaaaaaaaaa cap_2aaaaaaaaaaaaaaaaaaaaaaab

private theorem cap_2aaaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 50 12 [46,42,26,14,17,47,29,19,5,22,68,45,70,71,61,59,55,23,3,63,67,33,58,54,35,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 51 13 [21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 21 [46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 50 12 cap_2aaaaaaaaaaaaaaaaaaaaaaa cap_2aaaaaaaaaaaaaaaaaaaaaab

private theorem cap_2aaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 51 12 [21,46,42,26,14,17,37,47,29,19,40,5,22,45,70,71,61,23,3,63,33,62,54,35,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 52 13 [20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 20 [21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 51 12 cap_2aaaaaaaaaaaaaaaaaaaaaa cap_2aaaaaaaaaaaaaaaaaaaaab

private theorem cap_2aaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 52 12 [20,21,42,26,14,37,47,29,19,40,5,68,45,70,71,61,69,59,55,23,3,63,67,62,58,54,35,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 53 13 [64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 64 [20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 52 12 cap_2aaaaaaaaaaaaaaaaaaaaa cap_2aaaaaaaaaaaaaaaaaaaab

private theorem cap_2aaaaaaaaaaaaaaaaaaab : Cert.bounded ad 53 12 [64,20,46,42,26,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,23,48,63,33,62,35,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaaaaaaaa : Cert.bounded ad 54 13 [41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 41 [64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 53 12 cap_2aaaaaaaaaaaaaaaaaaaa cap_2aaaaaaaaaaaaaaaaaaab

private theorem cap_2aaaaaaaaaaaaaaaaaab : Cert.bounded ad 54 12 [41,64,20,21,46,42,14,17,37,47,19,40,5,68,45,70,71,61,55,48,63,67,33,62,58,54,35,39,44] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaaaaaaa : Cert.bounded ad 55 13 [49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 49 [41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 54 12 cap_2aaaaaaaaaaaaaaaaaaa cap_2aaaaaaaaaaaaaaaaaab

private theorem cap_2aaaaaaaaaaaaaaaaab : Cert.bounded ad 55 12 [49,41,64,20,21,46,42,26,14,17,37,29,19,40,22,70,71,61,69,23,48,3,63,33,62,58,54,35,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaaaaaa : Cert.bounded ad 56 13 [16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 16 [49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 55 12 cap_2aaaaaaaaaaaaaaaaaa cap_2aaaaaaaaaaaaaaaaab

private theorem cap_2aaaaaaaaaaaaaaaab : Cert.bounded ad 56 12 [16,49,41,64,20,21,46,42,26,14,17,37,19,40,5,22,68,45,70,59,55,23,3,63,67,62,58,35,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaaaaa : Cert.bounded ad 57 13 [18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 18 [16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 56 12 cap_2aaaaaaaaaaaaaaaaa cap_2aaaaaaaaaaaaaaaab

private theorem cap_2aaaaaaaaaaaaaaab : Cert.bounded ad 57 12 [18,16,49,41,64,20,21,46,26,14,17,37,47,29,19,5,22,68,70,61,69,55,48,3,63,67,33,58,35,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaaaa : Cert.bounded ad 58 13 [15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 15 [18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 57 12 cap_2aaaaaaaaaaaaaaaa cap_2aaaaaaaaaaaaaaab

private theorem cap_2aaaaaaaaaaaaaaba : Cert.bounded ad 57 12 [18,16,49,64,20,21,46,26,14,17,37,47,29,19,40,5,22,45,70,69,59,55,3,63,67,62,58,54,35,39,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaaabb : Cert.bounded ad 57 11 [18,16,49,64,20,21,46,26,14,17,37,47,29,19,5,22,70,69,55,3,63,67,58,35,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaaab : Cert.bounded ad 58 12 [15,18,16,49,64,20,21,46,26,14,17,37,47,29,19,40,5,22,45,70,69,59,55,3,63,67,62,58,54,35,39,10] = true := 
  combine 15 [18,16,49,64,20,21,46,26,14,17,37,47,29,19,40,5,22,45,70,69,59,55,3,63,67,62,58,54,35,39,10] 57 11 cap_2aaaaaaaaaaaaaaba cap_2aaaaaaaaaaaaaabb

private theorem cap_2aaaaaaaaaaaaaa : Cert.bounded ad 59 13 [11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 11 [15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 58 12 cap_2aaaaaaaaaaaaaaa cap_2aaaaaaaaaaaaaab

private theorem cap_2aaaaaaaaaaaaaba : Cert.bounded ad 58 12 [15,18,16,49,21,46,42,14,17,47,19,5,22,68,45,71,69,59,55,23,48,3,63,67,33,58,54,35,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaabb : Cert.bounded ad 58 11 [15,18,16,49,21,46,14,17,47,19,5,22,45,69,59,55,3,63,67,58,54,35,39,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaab : Cert.bounded ad 59 12 [11,15,18,16,49,21,46,42,14,17,47,19,5,22,68,45,71,69,59,55,23,48,3,63,67,33,58,54,35,39,44,10] = true := 
  combine 11 [15,18,16,49,21,46,42,14,17,47,19,5,22,68,45,71,69,59,55,23,48,3,63,67,33,58,54,35,39,44,10] 58 11 cap_2aaaaaaaaaaaaaba cap_2aaaaaaaaaaaaabb

private theorem cap_2aaaaaaaaaaaaa : Cert.bounded ad 60 13 [4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 4 [11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 59 12 cap_2aaaaaaaaaaaaaa cap_2aaaaaaaaaaaaab

private theorem cap_2aaaaaaaaaaaabaaaa : Cert.bounded ad 56 12 [49,41,20,21,46,26,14,17,37,47,29,40,5,22,68,45,70,71,61,59,55,48,3,67,33,35,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaabaaab : Cert.bounded ad 56 11 [49,41,20,21,46,26,14,17,37,40,5,22,68,45,70,59,55,3,67,35,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaabaaa : Cert.bounded ad 57 12 [18,49,41,20,21,46,26,14,17,37,47,29,40,5,22,68,45,70,71,61,59,55,48,3,67,33,35,39,44,10] = true := 
  combine 18 [49,41,20,21,46,26,14,17,37,47,29,40,5,22,68,45,70,71,61,59,55,48,3,67,33,35,39,44,10] 56 11 cap_2aaaaaaaaaaaabaaaa cap_2aaaaaaaaaaaabaaab

private theorem cap_2aaaaaaaaaaaabaab : Cert.bounded ad 57 11 [18,49,41,20,21,46,26,14,17,37,47,29,5,22,68,70,61,55,48,3,67,33,35,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaabaa : Cert.bounded ad 58 12 [15,18,49,41,20,21,46,26,14,17,37,47,29,40,5,22,68,45,70,71,61,59,55,48,3,67,33,35,39,44,10] = true := 
  combine 15 [18,49,41,20,21,46,26,14,17,37,47,29,40,5,22,68,45,70,71,61,59,55,48,3,67,33,35,39,44,10] 57 11 cap_2aaaaaaaaaaaabaaa cap_2aaaaaaaaaaaabaab

private theorem cap_2aaaaaaaaaaaabab : Cert.bounded ad 58 11 [15,18,49,20,21,46,26,14,17,37,47,29,40,5,22,45,70,59,55,3,67,35,39,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaaba : Cert.bounded ad 59 12 [11,15,18,49,41,20,21,46,26,14,17,37,47,29,40,5,22,68,45,70,71,61,59,55,48,3,67,33,35,39,44,10] = true := 
  combine 11 [15,18,49,41,20,21,46,26,14,17,37,47,29,40,5,22,68,45,70,71,61,59,55,48,3,67,33,35,39,44,10] 58 11 cap_2aaaaaaaaaaaabaa cap_2aaaaaaaaaaaabab

private theorem cap_2aaaaaaaaaaaabb : Cert.bounded ad 59 11 [11,15,18,49,21,46,14,17,47,5,22,68,45,71,59,55,48,3,67,33,35,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaaab : Cert.bounded ad 60 12 [4,11,15,18,49,41,20,21,46,26,14,17,37,47,29,40,5,22,68,45,70,71,61,59,55,48,3,67,33,35,39,44,10] = true := 
  combine 4 [11,15,18,49,41,20,21,46,26,14,17,37,47,29,40,5,22,68,45,70,71,61,59,55,48,3,67,33,35,39,44,10] 59 11 cap_2aaaaaaaaaaaaba cap_2aaaaaaaaaaaabb

private theorem cap_2aaaaaaaaaaaa : Cert.bounded ad 61 13 [30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 30 [4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 60 12 cap_2aaaaaaaaaaaaa cap_2aaaaaaaaaaaab

private theorem cap_2aaaaaaaaaaab : Cert.bounded ad 61 12 [30,4,11,15,18,16,49,41,64,46,42,26,14,17,37,29,19,40,5,22,68,70,69,59,55,23,48,3,67,62,58,35,39,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaa : Cert.bounded ad 62 13 [12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 12 [30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 61 12 cap_2aaaaaaaaaaaa cap_2aaaaaaaaaaab

private theorem cap_2aaaaaaaaaabaaaaaa : Cert.bounded ad 56 12 [16,49,41,20,46,42,26,14,17,37,47,29,19,40,5,22,71,69,23,48,3,63,33,62,54,35,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaabaaaaab : Cert.bounded ad 56 11 [16,49,41,20,46,42,26,14,17,37,19,40,5,22,23,3,63,62,35,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaabaaaaa : Cert.bounded ad 57 12 [18,16,49,41,20,46,42,26,14,17,37,47,29,19,40,5,22,71,69,23,48,3,63,33,62,54,35,39,44,10] = true := 
  combine 18 [16,49,41,20,46,42,26,14,17,37,47,29,19,40,5,22,71,69,23,48,3,63,33,62,54,35,39,44,10] 56 11 cap_2aaaaaaaaaabaaaaaa cap_2aaaaaaaaaabaaaaab

private theorem cap_2aaaaaaaaaabaaaab : Cert.bounded ad 57 11 [18,16,49,41,20,46,26,14,17,37,47,29,19,5,22,69,48,3,63,33,35,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaabaaaa : Cert.bounded ad 58 12 [15,18,16,49,41,20,46,42,26,14,17,37,47,29,19,40,5,22,71,69,23,48,3,63,33,62,54,35,39,44,10] = true := 
  combine 15 [18,16,49,41,20,46,42,26,14,17,37,47,29,19,40,5,22,71,69,23,48,3,63,33,62,54,35,39,44,10] 57 11 cap_2aaaaaaaaaabaaaaa cap_2aaaaaaaaaabaaaab

private theorem cap_2aaaaaaaaaabaaab : Cert.bounded ad 58 11 [15,18,16,49,20,46,26,14,17,37,47,29,19,40,5,22,69,3,63,62,54,35,39,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaabaaa : Cert.bounded ad 59 12 [11,15,18,16,49,41,20,46,42,26,14,17,37,47,29,19,40,5,22,71,69,23,48,3,63,33,62,54,35,39,44,10] = true := 
  combine 11 [15,18,16,49,41,20,46,42,26,14,17,37,47,29,19,40,5,22,71,69,23,48,3,63,33,62,54,35,39,44,10] 58 11 cap_2aaaaaaaaaabaaaa cap_2aaaaaaaaaabaaab

private theorem cap_2aaaaaaaaaabaab : Cert.bounded ad 59 11 [11,15,18,16,49,46,42,14,17,47,19,5,22,71,69,23,48,3,63,33,54,35,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaabaa : Cert.bounded ad 60 12 [4,11,15,18,16,49,41,20,46,42,26,14,17,37,47,29,19,40,5,22,71,69,23,48,3,63,33,62,54,35,39,44,10] = true := 
  combine 4 [11,15,18,16,49,41,20,46,42,26,14,17,37,47,29,19,40,5,22,71,69,23,48,3,63,33,62,54,35,39,44,10] 59 11 cap_2aaaaaaaaaabaaa cap_2aaaaaaaaaabaab

private theorem cap_2aaaaaaaaaabab : Cert.bounded ad 60 11 [4,11,15,18,49,41,20,46,26,14,17,37,47,29,40,5,22,71,48,3,33,35,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaaba : Cert.bounded ad 61 12 [30,4,11,15,18,16,49,41,20,46,42,26,14,17,37,47,29,19,40,5,22,71,69,23,48,3,63,33,62,54,35,39,44,10] = true := 
  combine 30 [4,11,15,18,16,49,41,20,46,42,26,14,17,37,47,29,19,40,5,22,71,69,23,48,3,63,33,62,54,35,39,44,10] 60 11 cap_2aaaaaaaaaabaa cap_2aaaaaaaaaabab

private theorem cap_2aaaaaaaaaabb : Cert.bounded ad 61 11 [30,4,11,15,18,16,49,41,46,42,26,14,17,37,29,19,40,5,22,69,23,48,3,62,35,39,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaab : Cert.bounded ad 62 12 [12,30,4,11,15,18,16,49,41,20,46,42,26,14,17,37,47,29,19,40,5,22,71,69,23,48,3,63,33,62,54,35,39,44,10] = true := 
  combine 12 [30,4,11,15,18,16,49,41,20,46,42,26,14,17,37,47,29,19,40,5,22,71,69,23,48,3,63,33,62,54,35,39,44,10] 61 11 cap_2aaaaaaaaaaba cap_2aaaaaaaaaabb

private theorem cap_2aaaaaaaaaa : Cert.bounded ad 63 13 [9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 9 [12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 62 12 cap_2aaaaaaaaaaa cap_2aaaaaaaaaab

private theorem cap_2aaaaaaaaabaaaaa : Cert.bounded ad 58 12 [15,18,16,49,41,64,20,21,46,42,17,37,47,29,19,40,5,22,68,45,70,71,69,55,63,67,62,58,35,39,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaabaaaab : Cert.bounded ad 58 11 [15,18,16,49,64,20,21,46,17,37,47,29,19,40,5,22,45,70,69,55,63,67,62,58,35,39,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaabaaaa : Cert.bounded ad 59 12 [11,15,18,16,49,41,64,20,21,46,42,17,37,47,29,19,40,5,22,68,45,70,71,69,55,63,67,62,58,35,39,10] = true := 
  combine 11 [15,18,16,49,41,64,20,21,46,42,17,37,47,29,19,40,5,22,68,45,70,71,69,55,63,67,62,58,35,39,10] 58 11 cap_2aaaaaaaaabaaaaa cap_2aaaaaaaaabaaaab

private theorem cap_2aaaaaaaaabaaab : Cert.bounded ad 59 11 [11,15,18,16,49,21,46,42,17,47,19,5,22,68,45,71,69,55,63,67,58,35,39,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaabaaa : Cert.bounded ad 60 12 [4,11,15,18,16,49,41,64,20,21,46,42,17,37,47,29,19,40,5,22,68,45,70,71,69,55,63,67,62,58,35,39,10] = true := 
  combine 4 [11,15,18,16,49,41,64,20,21,46,42,17,37,47,29,19,40,5,22,68,45,70,71,69,55,63,67,62,58,35,39,10] 59 11 cap_2aaaaaaaaabaaaa cap_2aaaaaaaaabaaab

private theorem cap_2aaaaaaaaabaab : Cert.bounded ad 60 11 [4,11,15,18,49,41,20,21,46,17,37,47,29,40,5,22,68,45,70,71,55,67,35,39,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaabaa : Cert.bounded ad 61 12 [30,4,11,15,18,16,49,41,64,20,21,46,42,17,37,47,29,19,40,5,22,68,45,70,71,69,55,63,67,62,58,35,39,10] = true := 
  combine 30 [4,11,15,18,16,49,41,64,20,21,46,42,17,37,47,29,19,40,5,22,68,45,70,71,69,55,63,67,62,58,35,39,10] 60 11 cap_2aaaaaaaaabaaa cap_2aaaaaaaaabaab

private theorem cap_2aaaaaaaaabab : Cert.bounded ad 61 11 [30,4,11,15,18,16,49,41,64,46,42,17,37,29,19,40,5,22,68,70,69,55,67,62,58,35,39,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaaba : Cert.bounded ad 62 12 [12,30,4,11,15,18,16,49,41,64,20,21,46,42,17,37,47,29,19,40,5,22,68,45,70,71,69,55,63,67,62,58,35,39,10] = true := 
  combine 12 [30,4,11,15,18,16,49,41,64,20,21,46,42,17,37,47,29,19,40,5,22,68,45,70,71,69,55,63,67,62,58,35,39,10] 61 11 cap_2aaaaaaaaabaa cap_2aaaaaaaaabab

private theorem cap_2aaaaaaaaabb : Cert.bounded ad 62 11 [12,30,4,11,15,18,16,49,41,20,46,42,17,37,47,29,19,40,5,22,71,69,63,62,35,39,10] = true := by decide +kernel

private theorem cap_2aaaaaaaaab : Cert.bounded ad 63 12 [9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,17,37,47,29,19,40,5,22,68,45,70,71,69,55,63,67,62,58,35,39,10] = true := 
  combine 9 [12,30,4,11,15,18,16,49,41,64,20,21,46,42,17,37,47,29,19,40,5,22,68,45,70,71,69,55,63,67,62,58,35,39,10] 62 11 cap_2aaaaaaaaaba cap_2aaaaaaaaabb

private theorem cap_2aaaaaaaaa : Cert.bounded ad 64 13 [38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 38 [9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 63 12 cap_2aaaaaaaaaa cap_2aaaaaaaaab

private theorem cap_2aaaaaaaabaaaaaaaa : Cert.bounded ad 56 12 [49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] = true := by decide +kernel

private theorem cap_2aaaaaaaabaaaaaaab : Cert.bounded ad 56 11 [49,41,64,20,21,46,42,26,14,17,37,19,40,5,68,45,70,59,55,63,67,39,44] = true := by decide +kernel

private theorem cap_2aaaaaaaabaaaaaaa : Cert.bounded ad 57 12 [18,49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] = true := 
  combine 18 [49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] 56 11 cap_2aaaaaaaabaaaaaaaa cap_2aaaaaaaabaaaaaaab

private theorem cap_2aaaaaaaabaaaaaab : Cert.bounded ad 57 11 [18,49,41,64,20,21,46,26,14,17,37,47,19,5,68,70,61,69,55,48,63,67,33,44] = true := by decide +kernel

private theorem cap_2aaaaaaaabaaaaaa : Cert.bounded ad 58 12 [15,18,49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] = true := 
  combine 15 [18,49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] 57 11 cap_2aaaaaaaabaaaaaaa cap_2aaaaaaaabaaaaaab

private theorem cap_2aaaaaaaabaaaaab : Cert.bounded ad 58 11 [15,18,49,64,20,21,46,26,14,17,37,47,19,40,5,45,70,69,59,55,63,67,39] = true := by decide +kernel

private theorem cap_2aaaaaaaabaaaaa : Cert.bounded ad 59 12 [11,15,18,49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] = true := 
  combine 11 [15,18,49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] 58 11 cap_2aaaaaaaabaaaaaa cap_2aaaaaaaabaaaaab

private theorem cap_2aaaaaaaabaaaab : Cert.bounded ad 59 11 [11,15,18,49,21,46,42,14,17,47,19,5,68,45,71,69,59,55,48,63,67,33,39,44] = true := by decide +kernel

private theorem cap_2aaaaaaaabaaaa : Cert.bounded ad 60 12 [4,11,15,18,49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] = true := 
  combine 4 [11,15,18,49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] 59 11 cap_2aaaaaaaabaaaaa cap_2aaaaaaaabaaaab

private theorem cap_2aaaaaaaabaaab : Cert.bounded ad 60 11 [4,11,15,18,49,41,20,21,46,26,14,17,37,47,40,5,68,45,70,71,61,59,55,48,67,33,39,44] = true := by decide +kernel

private theorem cap_2aaaaaaaabaaa : Cert.bounded ad 61 12 [30,4,11,15,18,49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] = true := 
  combine 30 [4,11,15,18,49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] 60 11 cap_2aaaaaaaabaaaa cap_2aaaaaaaabaaab

private theorem cap_2aaaaaaaabaab : Cert.bounded ad 61 11 [30,4,11,15,18,49,41,64,46,42,26,14,17,37,19,40,5,68,70,69,59,55,48,67,39] = true := by decide +kernel

private theorem cap_2aaaaaaaabaa : Cert.bounded ad 62 12 [12,30,4,11,15,18,49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] = true := 
  combine 12 [30,4,11,15,18,49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] 61 11 cap_2aaaaaaaabaaa cap_2aaaaaaaabaab

private theorem cap_2aaaaaaaabab : Cert.bounded ad 62 11 [12,30,4,11,15,18,49,41,20,46,42,26,14,17,37,47,19,40,5,71,69,48,63,33,39,44] = true := by decide +kernel

private theorem cap_2aaaaaaaaba : Cert.bounded ad 63 12 [9,12,30,4,11,15,18,49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] = true := 
  combine 9 [12,30,4,11,15,18,49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] 62 11 cap_2aaaaaaaabaa cap_2aaaaaaaabab

private theorem cap_2aaaaaaaabb : Cert.bounded ad 63 11 [9,12,30,4,11,15,18,49,41,64,20,21,46,42,17,37,47,19,40,5,68,45,70,71,69,55,63,67,39] = true := by decide +kernel

private theorem cap_2aaaaaaaab : Cert.bounded ad 64 12 [38,9,12,30,4,11,15,18,49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] = true := 
  combine 38 [9,12,30,4,11,15,18,49,41,64,20,21,46,42,26,14,17,37,47,19,40,5,68,45,70,71,61,69,59,55,48,63,67,33,39,44] 63 11 cap_2aaaaaaaaba cap_2aaaaaaaabb

private theorem cap_2aaaaaaaa : Cert.bounded ad 65 13 [43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 43 [38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 64 12 cap_2aaaaaaaaa cap_2aaaaaaaab

private theorem cap_2aaaaaaabaaaaa : Cert.bounded ad 60 12 [4,18,16,49,41,20,21,46,42,26,17,29,40,5,22,68,45,70,71,61,59,23,48,67,33,62,58,54,35,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaabaaaab : Cert.bounded ad 60 11 [4,18,49,41,20,21,46,26,17,29,40,5,22,68,45,70,71,61,59,48,67,33,35,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaabaaaa : Cert.bounded ad 61 12 [30,4,18,16,49,41,20,21,46,42,26,17,29,40,5,22,68,45,70,71,61,59,23,48,67,33,62,58,54,35,39,44,10] = true := 
  combine 30 [4,18,16,49,41,20,21,46,42,26,17,29,40,5,22,68,45,70,71,61,59,23,48,67,33,62,58,54,35,39,44,10] 60 11 cap_2aaaaaaabaaaaa cap_2aaaaaaabaaaab

private theorem cap_2aaaaaaabaaab : Cert.bounded ad 61 11 [30,4,18,16,49,41,46,42,26,17,29,40,5,22,68,70,59,23,48,67,62,58,35,39,10] = true := by decide +kernel

private theorem cap_2aaaaaaabaaa : Cert.bounded ad 62 12 [12,30,4,18,16,49,41,20,21,46,42,26,17,29,40,5,22,68,45,70,71,61,59,23,48,67,33,62,58,54,35,39,44,10] = true := 
  combine 12 [30,4,18,16,49,41,20,21,46,42,26,17,29,40,5,22,68,45,70,71,61,59,23,48,67,33,62,58,54,35,39,44,10] 61 11 cap_2aaaaaaabaaaa cap_2aaaaaaabaaab

private theorem cap_2aaaaaaabaab : Cert.bounded ad 62 11 [12,30,4,18,16,49,41,20,46,42,26,17,29,40,5,22,71,23,48,33,62,54,35,39,44,10] = true := by decide +kernel

private theorem cap_2aaaaaaabaa : Cert.bounded ad 63 12 [9,12,30,4,18,16,49,41,20,21,46,42,26,17,29,40,5,22,68,45,70,71,61,59,23,48,67,33,62,58,54,35,39,44,10] = true := 
  combine 9 [12,30,4,18,16,49,41,20,21,46,42,26,17,29,40,5,22,68,45,70,71,61,59,23,48,67,33,62,58,54,35,39,44,10] 62 11 cap_2aaaaaaabaaa cap_2aaaaaaabaab

private theorem cap_2aaaaaaabab : Cert.bounded ad 63 11 [9,12,30,4,18,16,49,41,20,21,46,42,17,29,40,5,22,68,45,70,71,67,62,58,35,39,10] = true := by decide +kernel

private theorem cap_2aaaaaaaba : Cert.bounded ad 64 12 [38,9,12,30,4,18,16,49,41,20,21,46,42,26,17,29,40,5,22,68,45,70,71,61,59,23,48,67,33,62,58,54,35,39,44,10] = true := 
  combine 38 [9,12,30,4,18,16,49,41,20,21,46,42,26,17,29,40,5,22,68,45,70,71,61,59,23,48,67,33,62,58,54,35,39,44,10] 63 11 cap_2aaaaaaabaa cap_2aaaaaaabab

private theorem cap_2aaaaaaabb : Cert.bounded ad 64 11 [38,9,12,30,4,18,49,41,20,21,46,42,26,17,40,5,68,45,70,71,61,59,48,67,33,39,44] = true := by decide +kernel

private theorem cap_2aaaaaaab : Cert.bounded ad 65 12 [43,38,9,12,30,4,18,16,49,41,20,21,46,42,26,17,29,40,5,22,68,45,70,71,61,59,23,48,67,33,62,58,54,35,39,44,10] = true := 
  combine 43 [38,9,12,30,4,18,16,49,41,20,21,46,42,26,17,29,40,5,22,68,45,70,71,61,59,23,48,67,33,62,58,54,35,39,44,10] 64 11 cap_2aaaaaaaba cap_2aaaaaaabb

private theorem cap_2aaaaaaa : Cert.bounded ad 66 13 [34,43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 34 [43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 65 12 cap_2aaaaaaaa cap_2aaaaaaab

private theorem cap_2aaaaaabaaaaaa : Cert.bounded ad 60 12 [4,15,18,16,49,41,64,20,21,46,42,26,17,47,29,19,5,22,68,70,71,61,69,23,48,63,67,33,58,35,44,10] = true := by decide +kernel

private theorem cap_2aaaaaabaaaaab : Cert.bounded ad 60 11 [4,15,18,49,41,20,21,46,26,17,47,29,5,22,68,70,71,61,48,67,33,35,44,10] = true := by decide +kernel

private theorem cap_2aaaaaabaaaaa : Cert.bounded ad 61 12 [30,4,15,18,16,49,41,64,20,21,46,42,26,17,47,29,19,5,22,68,70,71,61,69,23,48,63,67,33,58,35,44,10] = true := 
  combine 30 [4,15,18,16,49,41,64,20,21,46,42,26,17,47,29,19,5,22,68,70,71,61,69,23,48,63,67,33,58,35,44,10] 60 11 cap_2aaaaaabaaaaaa cap_2aaaaaabaaaaab

private theorem cap_2aaaaaabaaaab : Cert.bounded ad 61 11 [30,4,15,18,16,49,41,64,46,42,26,17,29,19,5,22,68,70,69,23,48,67,58,35,10] = true := by decide +kernel

private theorem cap_2aaaaaabaaaa : Cert.bounded ad 62 12 [12,30,4,15,18,16,49,41,64,20,21,46,42,26,17,47,29,19,5,22,68,70,71,61,69,23,48,63,67,33,58,35,44,10] = true := 
  combine 12 [30,4,15,18,16,49,41,64,20,21,46,42,26,17,47,29,19,5,22,68,70,71,61,69,23,48,63,67,33,58,35,44,10] 61 11 cap_2aaaaaabaaaaa cap_2aaaaaabaaaab

private theorem cap_2aaaaaabaaab : Cert.bounded ad 62 11 [12,30,4,15,18,16,49,41,20,46,42,26,17,47,29,19,5,22,71,69,23,48,63,33,35,44,10] = true := by decide +kernel

private theorem cap_2aaaaaabaaa : Cert.bounded ad 63 12 [9,12,30,4,15,18,16,49,41,64,20,21,46,42,26,17,47,29,19,5,22,68,70,71,61,69,23,48,63,67,33,58,35,44,10] = true := 
  combine 9 [12,30,4,15,18,16,49,41,64,20,21,46,42,26,17,47,29,19,5,22,68,70,71,61,69,23,48,63,67,33,58,35,44,10] 62 11 cap_2aaaaaabaaaa cap_2aaaaaabaaab

private theorem cap_2aaaaaabaab : Cert.bounded ad 63 11 [9,12,30,4,15,18,16,49,41,64,20,21,46,42,17,47,29,19,5,22,68,70,71,69,63,67,58,35,10] = true := by decide +kernel

private theorem cap_2aaaaaabaa : Cert.bounded ad 64 12 [38,9,12,30,4,15,18,16,49,41,64,20,21,46,42,26,17,47,29,19,5,22,68,70,71,61,69,23,48,63,67,33,58,35,44,10] = true := 
  combine 38 [9,12,30,4,15,18,16,49,41,64,20,21,46,42,26,17,47,29,19,5,22,68,70,71,61,69,23,48,63,67,33,58,35,44,10] 63 11 cap_2aaaaaabaaa cap_2aaaaaabaab

private theorem cap_2aaaaaabab : Cert.bounded ad 64 11 [38,9,12,30,4,15,18,49,41,64,20,21,46,42,26,17,47,19,5,68,70,71,61,69,48,63,67,33,44] = true := by decide +kernel

private theorem cap_2aaaaaaba : Cert.bounded ad 65 12 [43,38,9,12,30,4,15,18,16,49,41,64,20,21,46,42,26,17,47,29,19,5,22,68,70,71,61,69,23,48,63,67,33,58,35,44,10] = true := 
  combine 43 [38,9,12,30,4,15,18,16,49,41,64,20,21,46,42,26,17,47,29,19,5,22,68,70,71,61,69,23,48,63,67,33,58,35,44,10] 64 11 cap_2aaaaaabaa cap_2aaaaaabab

private theorem cap_2aaaaaabb : Cert.bounded ad 65 11 [43,38,9,12,30,4,18,16,49,41,20,21,46,42,26,17,29,5,22,68,70,71,61,23,48,67,33,58,35,44,10] = true := by decide +kernel

private theorem cap_2aaaaaab : Cert.bounded ad 66 12 [34,43,38,9,12,30,4,15,18,16,49,41,64,20,21,46,42,26,17,47,29,19,5,22,68,70,71,61,69,23,48,63,67,33,58,35,44,10] = true := 
  combine 34 [43,38,9,12,30,4,15,18,16,49,41,64,20,21,46,42,26,17,47,29,19,5,22,68,70,71,61,69,23,48,63,67,33,58,35,44,10] 65 11 cap_2aaaaaaba cap_2aaaaaabb

private theorem cap_2aaaaaa : Cert.bounded ad 67 13 [28,34,43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 28 [34,43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 66 12 cap_2aaaaaaa cap_2aaaaaab

private theorem cap_2aaaaabaaaaaa : Cert.bounded ad 61 12 [4,11,15,16,64,21,46,42,26,14,17,47,29,19,5,22,68,70,71,61,69,59,55,23,48,3,67,33,58,54,44,10] = true := by decide +kernel

private theorem cap_2aaaaabaaaaab : Cert.bounded ad 61 11 [4,11,15,21,46,26,14,17,47,29,5,22,68,70,71,61,59,55,48,3,67,33,44,10] = true := by decide +kernel

private theorem cap_2aaaaabaaaaa : Cert.bounded ad 62 12 [30,4,11,15,16,64,21,46,42,26,14,17,47,29,19,5,22,68,70,71,61,69,59,55,23,48,3,67,33,58,54,44,10] = true := 
  combine 30 [4,11,15,16,64,21,46,42,26,14,17,47,29,19,5,22,68,70,71,61,69,59,55,23,48,3,67,33,58,54,44,10] 61 11 cap_2aaaaabaaaaaa cap_2aaaaabaaaaab

private theorem cap_2aaaaabaaaab : Cert.bounded ad 62 11 [30,4,11,15,16,64,46,42,26,14,17,29,19,5,22,68,70,69,59,55,23,48,3,67,58,10] = true := by decide +kernel

private theorem cap_2aaaaabaaaa : Cert.bounded ad 63 12 [12,30,4,11,15,16,64,21,46,42,26,14,17,47,29,19,5,22,68,70,71,61,69,59,55,23,48,3,67,33,58,54,44,10] = true := 
  combine 12 [30,4,11,15,16,64,21,46,42,26,14,17,47,29,19,5,22,68,70,71,61,69,59,55,23,48,3,67,33,58,54,44,10] 62 11 cap_2aaaaabaaaaa cap_2aaaaabaaaab

private theorem cap_2aaaaabaaab : Cert.bounded ad 63 11 [12,30,4,11,15,16,46,42,26,14,17,47,29,19,5,22,71,69,23,48,3,33,54,44,10] = true := by decide +kernel

private theorem cap_2aaaaabaaa : Cert.bounded ad 64 12 [9,12,30,4,11,15,16,64,21,46,42,26,14,17,47,29,19,5,22,68,70,71,61,69,59,55,23,48,3,67,33,58,54,44,10] = true := 
  combine 9 [12,30,4,11,15,16,64,21,46,42,26,14,17,47,29,19,5,22,68,70,71,61,69,59,55,23,48,3,67,33,58,54,44,10] 63 11 cap_2aaaaabaaaa cap_2aaaaabaaab

private theorem cap_2aaaaabaab : Cert.bounded ad 64 11 [9,12,30,4,11,15,64,21,46,42,26,14,17,47,19,5,68,70,71,61,69,59,55,48,67,33,44] = true := by decide +kernel

private theorem cap_2aaaaabaa : Cert.bounded ad 65 12 [43,9,12,30,4,11,15,16,64,21,46,42,26,14,17,47,29,19,5,22,68,70,71,61,69,59,55,23,48,3,67,33,58,54,44,10] = true := 
  combine 43 [9,12,30,4,11,15,16,64,21,46,42,26,14,17,47,29,19,5,22,68,70,71,61,69,59,55,23,48,3,67,33,58,54,44,10] 64 11 cap_2aaaaabaaa cap_2aaaaabaab

private theorem cap_2aaaaabab : Cert.bounded ad 65 11 [43,9,12,30,4,16,21,46,42,26,17,29,5,22,68,70,71,61,59,23,48,67,33,58,54,44,10] = true := by decide +kernel

private theorem cap_2aaaaaba : Cert.bounded ad 66 12 [34,43,9,12,30,4,11,15,16,64,21,46,42,26,14,17,47,29,19,5,22,68,70,71,61,69,59,55,23,48,3,67,33,58,54,44,10] = true := 
  combine 34 [43,9,12,30,4,11,15,16,64,21,46,42,26,14,17,47,29,19,5,22,68,70,71,61,69,59,55,23,48,3,67,33,58,54,44,10] 65 11 cap_2aaaaabaa cap_2aaaaabab

private theorem cap_2aaaaabb : Cert.bounded ad 66 11 [34,43,9,12,30,4,15,16,64,21,46,42,26,17,47,29,19,5,22,68,70,71,61,69,23,48,67,33,58,44,10] = true := by decide +kernel

private theorem cap_2aaaaab : Cert.bounded ad 67 12 [28,34,43,9,12,30,4,11,15,16,64,21,46,42,26,14,17,47,29,19,5,22,68,70,71,61,69,59,55,23,48,3,67,33,58,54,44,10] = true := 
  combine 28 [34,43,9,12,30,4,11,15,16,64,21,46,42,26,14,17,47,29,19,5,22,68,70,71,61,69,59,55,23,48,3,67,33,58,54,44,10] 66 11 cap_2aaaaaba cap_2aaaaabb

private theorem cap_2aaaaa : Cert.bounded ad 68 13 [8,28,34,43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 8 [28,34,43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 67 12 cap_2aaaaaa cap_2aaaaab

private theorem cap_2aaaabaaaaaaaa : Cert.bounded ad 60 12 [11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] = true := by decide +kernel

private theorem cap_2aaaabaaaaaaab : Cert.bounded ad 60 11 [11,18,16,21,46,42,14,17,19,5,22,45,71,69,59,23,3,63,67,58,54,39,10] = true := by decide +kernel

private theorem cap_2aaaabaaaaaaa : Cert.bounded ad 61 12 [4,11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] = true := 
  combine 4 [11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] 60 11 cap_2aaaabaaaaaaaa cap_2aaaabaaaaaaab

private theorem cap_2aaaabaaaaaab : Cert.bounded ad 61 11 [4,11,18,16,41,64,46,42,26,14,17,29,19,40,5,22,70,69,59,23,3,67,62,58,39,10] = true := by decide +kernel

private theorem cap_2aaaabaaaaaa : Cert.bounded ad 62 12 [12,4,11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] = true := 
  combine 12 [4,11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] 61 11 cap_2aaaabaaaaaaa cap_2aaaabaaaaaab

private theorem cap_2aaaabaaaaab : Cert.bounded ad 62 11 [12,4,11,18,16,41,20,46,42,26,14,17,29,19,40,5,22,71,69,23,3,63,62,54,39,10] = true := by decide +kernel

private theorem cap_2aaaabaaaaa : Cert.bounded ad 63 12 [9,12,4,11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] = true := 
  combine 9 [12,4,11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] 62 11 cap_2aaaabaaaaaa cap_2aaaabaaaaab

private theorem cap_2aaaabaaaab : Cert.bounded ad 63 11 [9,12,4,11,18,16,41,64,20,21,46,42,17,29,19,40,5,22,45,70,71,69,63,67,62,58,39,10] = true := by decide +kernel

private theorem cap_2aaaabaaaa : Cert.bounded ad 64 12 [38,9,12,4,11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] = true := 
  combine 38 [9,12,4,11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] 63 11 cap_2aaaabaaaaa cap_2aaaabaaaab

private theorem cap_2aaaabaaab : Cert.bounded ad 64 11 [38,9,12,4,11,18,41,64,20,21,46,42,26,14,17,19,40,5,45,70,71,69,59,63,67,39] = true := by decide +kernel

private theorem cap_2aaaabaaa : Cert.bounded ad 65 12 [43,38,9,12,4,11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] = true := 
  combine 43 [38,9,12,4,11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] 64 11 cap_2aaaabaaaa cap_2aaaabaaab

private theorem cap_2aaaabaab : Cert.bounded ad 65 11 [43,38,9,12,4,18,16,41,20,21,46,42,26,17,29,40,5,22,45,70,71,59,23,67,62,58,54,39,10] = true := by decide +kernel

private theorem cap_2aaaabaa : Cert.bounded ad 66 12 [34,43,38,9,12,4,11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] = true := 
  combine 34 [43,38,9,12,4,11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] 65 11 cap_2aaaabaaa cap_2aaaabaab

private theorem cap_2aaaabab : Cert.bounded ad 66 11 [34,43,38,9,12,4,18,16,41,64,20,21,46,42,26,17,29,19,5,22,70,71,69,23,63,67,58,10] = true := by decide +kernel

private theorem cap_2aaaaba : Cert.bounded ad 67 12 [28,34,43,38,9,12,4,11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] = true := 
  combine 28 [34,43,38,9,12,4,11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] 66 11 cap_2aaaabaa cap_2aaaabab

private theorem cap_2aaaabb : Cert.bounded ad 67 11 [28,34,43,9,12,4,11,16,64,21,46,42,26,14,17,29,19,5,22,70,71,69,59,23,3,67,58,54,10] = true := by decide +kernel

private theorem cap_2aaaab : Cert.bounded ad 68 12 [8,28,34,43,38,9,12,4,11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] = true := 
  combine 8 [28,34,43,38,9,12,4,11,18,16,41,64,20,21,46,42,26,14,17,29,19,40,5,22,45,70,71,69,59,23,3,63,67,62,58,54,39,10] 67 11 cap_2aaaaba cap_2aaaabb

private theorem cap_2aaaa : Cert.bounded ad 69 13 [6,8,28,34,43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 6 [8,28,34,43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 68 12 cap_2aaaaa cap_2aaaab

private theorem cap_2aaabaaaaaa : Cert.bounded ad 63 12 [9,12,30,4,11,15,16,49,41,64,46,42,26,14,17,37,47,29,19,40,68,70,71,61,69,59,55,48,67,33,62,58,54,39] = true := by decide +kernel

private theorem cap_2aaabaaaaab : Cert.bounded ad 63 11 [9,12,30,4,11,15,16,49,41,64,46,42,17,37,47,29,19,40,68,70,71,69,55,67,62,58,39] = true := by decide +kernel

private theorem cap_2aaabaaaaa : Cert.bounded ad 64 12 [38,9,12,30,4,11,15,16,49,41,64,46,42,26,14,17,37,47,29,19,40,68,70,71,61,69,59,55,48,67,33,62,58,54,39] = true := 
  combine 38 [9,12,30,4,11,15,16,49,41,64,46,42,26,14,17,37,47,29,19,40,68,70,71,61,69,59,55,48,67,33,62,58,54,39] 63 11 cap_2aaabaaaaaa cap_2aaabaaaaab

private theorem cap_2aaabaaaab : Cert.bounded ad 64 11 [38,9,12,30,4,11,15,49,41,64,46,42,26,14,17,37,47,19,40,68,70,71,61,69,59,55,48,67,33,39] = true := by decide +kernel

private theorem cap_2aaabaaaa : Cert.bounded ad 65 12 [43,38,9,12,30,4,11,15,16,49,41,64,46,42,26,14,17,37,47,29,19,40,68,70,71,61,69,59,55,48,67,33,62,58,54,39] = true := 
  combine 43 [38,9,12,30,4,11,15,16,49,41,64,46,42,26,14,17,37,47,29,19,40,68,70,71,61,69,59,55,48,67,33,62,58,54,39] 64 11 cap_2aaabaaaaa cap_2aaabaaaab

private theorem cap_2aaabaaab : Cert.bounded ad 65 11 [43,38,9,12,30,4,16,49,41,46,42,26,17,29,40,68,70,71,61,59,48,67,33,62,58,54,39] = true := by decide +kernel

private theorem cap_2aaabaaa : Cert.bounded ad 66 12 [34,43,38,9,12,30,4,11,15,16,49,41,64,46,42,26,14,17,37,47,29,19,40,68,70,71,61,69,59,55,48,67,33,62,58,54,39] = true := 
  combine 34 [43,38,9,12,30,4,11,15,16,49,41,64,46,42,26,14,17,37,47,29,19,40,68,70,71,61,69,59,55,48,67,33,62,58,54,39] 65 11 cap_2aaabaaaa cap_2aaabaaab

private theorem cap_2aaabaab : Cert.bounded ad 66 11 [34,43,38,9,12,30,4,15,16,49,41,64,46,42,26,17,47,29,19,68,70,71,61,69,48,67,33,58] = true := by decide +kernel

private theorem cap_2aaabaa : Cert.bounded ad 67 12 [28,34,43,38,9,12,30,4,11,15,16,49,41,64,46,42,26,14,17,37,47,29,19,40,68,70,71,61,69,59,55,48,67,33,62,58,54,39] = true := 
  combine 28 [34,43,38,9,12,30,4,11,15,16,49,41,64,46,42,26,14,17,37,47,29,19,40,68,70,71,61,69,59,55,48,67,33,62,58,54,39] 66 11 cap_2aaabaaa cap_2aaabaab

private theorem cap_2aaabab : Cert.bounded ad 67 11 [28,34,43,9,12,30,4,11,15,16,64,46,42,26,14,17,47,29,19,68,70,71,61,69,59,55,48,67,33,58,54] = true := by decide +kernel

private theorem cap_2aaaba : Cert.bounded ad 68 12 [8,28,34,43,38,9,12,30,4,11,15,16,49,41,64,46,42,26,14,17,37,47,29,19,40,68,70,71,61,69,59,55,48,67,33,62,58,54,39] = true := 
  combine 8 [28,34,43,38,9,12,30,4,11,15,16,49,41,64,46,42,26,14,17,37,47,29,19,40,68,70,71,61,69,59,55,48,67,33,62,58,54,39] 67 11 cap_2aaabaa cap_2aaabab

private theorem cap_2aaabb : Cert.bounded ad 68 11 [8,28,34,43,38,9,12,4,11,16,41,64,46,42,26,14,17,29,19,40,70,71,69,59,67,62,58,54,39] = true := by decide +kernel

private theorem cap_2aaab : Cert.bounded ad 69 12 [6,8,28,34,43,38,9,12,30,4,11,15,16,49,41,64,46,42,26,14,17,37,47,29,19,40,68,70,71,61,69,59,55,48,67,33,62,58,54,39] = true := 
  combine 6 [8,28,34,43,38,9,12,30,4,11,15,16,49,41,64,46,42,26,14,17,37,47,29,19,40,68,70,71,61,69,59,55,48,67,33,62,58,54,39] 68 11 cap_2aaaba cap_2aaabb

private theorem cap_2aaa : Cert.bounded ad 70 13 [53,6,8,28,34,43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 53 [6,8,28,34,43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 69 12 cap_2aaaa cap_2aaab

private theorem cap_2aabaaaaaaa : Cert.bounded ad 63 12 [9,12,30,4,11,15,16,49,64,20,21,42,14,17,47,29,19,40,5,68,45,71,61,69,55,23,48,3,67,33,58,54,35,39] = true := by decide +kernel

private theorem cap_2aabaaaaaab : Cert.bounded ad 63 11 [9,12,30,4,11,15,16,49,64,20,21,42,17,47,29,19,40,5,68,45,71,69,55,67,58,35,39] = true := by decide +kernel

private theorem cap_2aabaaaaaa : Cert.bounded ad 64 12 [38,9,12,30,4,11,15,16,49,64,20,21,42,14,17,47,29,19,40,5,68,45,71,61,69,55,23,48,3,67,33,58,54,35,39] = true := 
  combine 38 [9,12,30,4,11,15,16,49,64,20,21,42,14,17,47,29,19,40,5,68,45,71,61,69,55,23,48,3,67,33,58,54,35,39] 63 11 cap_2aabaaaaaaa cap_2aabaaaaaab

private theorem cap_2aabaaaaab : Cert.bounded ad 64 11 [38,9,12,30,4,11,15,49,64,20,21,42,14,17,47,19,40,5,68,45,71,61,69,55,48,67,33,39] = true := by decide +kernel

private theorem cap_2aabaaaaa : Cert.bounded ad 65 12 [43,38,9,12,30,4,11,15,16,49,64,20,21,42,14,17,47,29,19,40,5,68,45,71,61,69,55,23,48,3,67,33,58,54,35,39] = true := 
  combine 43 [38,9,12,30,4,11,15,16,49,64,20,21,42,14,17,47,29,19,40,5,68,45,71,61,69,55,23,48,3,67,33,58,54,35,39] 64 11 cap_2aabaaaaaa cap_2aabaaaaab

private theorem cap_2aabaaaab : Cert.bounded ad 65 11 [43,38,9,12,30,4,16,49,20,21,42,17,29,40,5,68,45,71,61,23,48,67,33,58,54,35,39] = true := by decide +kernel

private theorem cap_2aabaaaa : Cert.bounded ad 66 12 [34,43,38,9,12,30,4,11,15,16,49,64,20,21,42,14,17,47,29,19,40,5,68,45,71,61,69,55,23,48,3,67,33,58,54,35,39] = true := 
  combine 34 [43,38,9,12,30,4,11,15,16,49,64,20,21,42,14,17,47,29,19,40,5,68,45,71,61,69,55,23,48,3,67,33,58,54,35,39] 65 11 cap_2aabaaaaa cap_2aabaaaab

private theorem cap_2aabaaab : Cert.bounded ad 66 11 [34,43,38,9,12,30,4,15,16,49,64,20,21,42,17,47,29,19,5,68,71,61,69,23,48,67,33,58,35] = true := by decide +kernel

private theorem cap_2aabaaa : Cert.bounded ad 67 12 [28,34,43,38,9,12,30,4,11,15,16,49,64,20,21,42,14,17,47,29,19,40,5,68,45,71,61,69,55,23,48,3,67,33,58,54,35,39] = true := 
  combine 28 [34,43,38,9,12,30,4,11,15,16,49,64,20,21,42,14,17,47,29,19,40,5,68,45,71,61,69,55,23,48,3,67,33,58,54,35,39] 66 11 cap_2aabaaaa cap_2aabaaab

private theorem cap_2aabaab : Cert.bounded ad 67 11 [28,34,43,9,12,30,4,11,15,16,64,21,42,14,17,47,29,19,5,68,71,61,69,55,23,48,3,67,33,58,54] = true := by decide +kernel

private theorem cap_2aabaa : Cert.bounded ad 68 12 [8,28,34,43,38,9,12,30,4,11,15,16,49,64,20,21,42,14,17,47,29,19,40,5,68,45,71,61,69,55,23,48,3,67,33,58,54,35,39] = true := 
  combine 8 [28,34,43,38,9,12,30,4,11,15,16,49,64,20,21,42,14,17,47,29,19,40,5,68,45,71,61,69,55,23,48,3,67,33,58,54,35,39] 67 11 cap_2aabaaa cap_2aabaab

private theorem cap_2aabab : Cert.bounded ad 68 11 [8,28,34,43,38,9,12,4,11,16,64,20,21,42,14,17,29,19,40,5,45,71,69,23,3,67,58,54,39] = true := by decide +kernel

private theorem cap_2aaba : Cert.bounded ad 69 12 [6,8,28,34,43,38,9,12,30,4,11,15,16,49,64,20,21,42,14,17,47,29,19,40,5,68,45,71,61,69,55,23,48,3,67,33,58,54,35,39] = true := 
  combine 6 [8,28,34,43,38,9,12,30,4,11,15,16,49,64,20,21,42,14,17,47,29,19,40,5,68,45,71,61,69,55,23,48,3,67,33,58,54,35,39] 68 11 cap_2aabaa cap_2aabab

private theorem cap_2aabb : Cert.bounded ad 69 11 [6,8,28,34,43,38,9,12,30,4,11,15,16,49,64,42,14,17,47,29,19,40,68,71,61,69,55,48,67,33,58,54,39] = true := by decide +kernel

private theorem cap_2aab : Cert.bounded ad 70 12 [53,6,8,28,34,43,38,9,12,30,4,11,15,16,49,64,20,21,42,14,17,47,29,19,40,5,68,45,71,61,69,55,23,48,3,67,33,58,54,35,39] = true := 
  combine 53 [6,8,28,34,43,38,9,12,30,4,11,15,16,49,64,20,21,42,14,17,47,29,19,40,5,68,45,71,61,69,55,23,48,3,67,33,58,54,35,39] 69 11 cap_2aaba cap_2aabb

private theorem cap_2aa : Cert.bounded ad 71 13 [7,53,6,8,28,34,43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 7 [53,6,8,28,34,43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 70 12 cap_2aaa cap_2aab

private theorem cap_2abaaaaaaaaa : Cert.bounded ad 62 12 [30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] = true := by decide +kernel

private theorem cap_2abaaaaaaaab : Cert.bounded ad 62 11 [30,11,15,18,16,49,41,64,42,26,14,37,29,40,5,68,70,59,55,23,48,3,67,62,58,35,10] = true := by decide +kernel

private theorem cap_2abaaaaaaaa : Cert.bounded ad 63 12 [12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] = true := 
  combine 12 [30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] 62 11 cap_2abaaaaaaaaa cap_2abaaaaaaaab

private theorem cap_2abaaaaaaab : Cert.bounded ad 63 11 [12,30,11,15,18,16,49,41,64,20,21,42,37,29,40,5,68,45,70,55,67,62,58,35,10] = true := by decide +kernel

private theorem cap_2abaaaaaaa : Cert.bounded ad 64 12 [38,12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] = true := 
  combine 38 [12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] 63 11 cap_2abaaaaaaaa cap_2abaaaaaaab

private theorem cap_2abaaaaaab : Cert.bounded ad 64 11 [38,12,30,11,15,18,49,41,64,20,21,42,26,14,37,40,5,68,45,70,61,59,55,48,67,33,44] = true := by decide +kernel

private theorem cap_2abaaaaaa : Cert.bounded ad 65 12 [43,38,12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] = true := 
  combine 43 [38,12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] 64 11 cap_2abaaaaaaa cap_2abaaaaaab

private theorem cap_2abaaaaab : Cert.bounded ad 65 11 [43,38,12,30,18,16,49,41,20,21,42,26,29,40,5,68,45,70,61,59,23,48,67,33,62,58,35,44,10] = true := by decide +kernel

private theorem cap_2abaaaaa : Cert.bounded ad 66 12 [34,43,38,12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] = true := 
  combine 34 [43,38,12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] 65 11 cap_2abaaaaaa cap_2abaaaaab

private theorem cap_2abaaaab : Cert.bounded ad 66 11 [34,43,38,12,30,15,18,16,49,41,64,20,21,42,26,29,5,68,70,61,23,48,67,33,58,35,44,10] = true := by decide +kernel

private theorem cap_2abaaaa : Cert.bounded ad 67 12 [28,34,43,38,12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] = true := 
  combine 28 [34,43,38,12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] 66 11 cap_2abaaaaa cap_2abaaaab

private theorem cap_2abaaab : Cert.bounded ad 67 11 [28,34,43,12,30,11,15,16,64,21,42,26,14,29,5,68,70,61,59,55,23,48,3,67,33,58,44,10] = true := by decide +kernel

private theorem cap_2abaaa : Cert.bounded ad 68 12 [8,28,34,43,38,12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] = true := 
  combine 8 [28,34,43,38,12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] 67 11 cap_2abaaaa cap_2abaaab

private theorem cap_2abaab : Cert.bounded ad 68 11 [8,28,34,43,38,12,11,18,16,41,64,20,21,42,26,14,29,40,5,45,70,59,23,3,67,62,58,10] = true := by decide +kernel

private theorem cap_2abaa : Cert.bounded ad 69 12 [6,8,28,34,43,38,12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] = true := 
  combine 6 [8,28,34,43,38,12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] 68 11 cap_2abaaa cap_2abaab

private theorem cap_2abab : Cert.bounded ad 69 11 [6,8,28,34,43,38,12,30,11,15,16,49,41,64,42,26,14,37,29,40,68,70,61,59,55,48,67,33,62,58] = true := by decide +kernel

private theorem cap_2aba : Cert.bounded ad 70 12 [53,6,8,28,34,43,38,12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] = true := 
  combine 53 [6,8,28,34,43,38,12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] 69 11 cap_2abaa cap_2abab

private theorem cap_2abb : Cert.bounded ad 70 11 [53,6,8,28,34,43,38,12,30,11,15,16,49,64,20,21,42,14,29,40,5,68,45,61,55,23,48,3,67,33,58,35] = true := by decide +kernel

private theorem cap_2ab : Cert.bounded ad 71 12 [7,53,6,8,28,34,43,38,12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] = true := 
  combine 7 [53,6,8,28,34,43,38,12,30,11,15,18,16,49,41,64,20,21,42,26,14,37,29,40,5,68,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] 70 11 cap_2aba cap_2abb

private theorem cap_2a : Cert.bounded ad 72 13 [31,7,53,6,8,28,34,43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] = true := 
  combine 31 [7,53,6,8,28,34,43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 71 12 cap_2aa cap_2ab

private theorem cap_2baaaaaaaaa : Cert.bounded ad 63 12 [4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] = true := by decide +kernel

private theorem cap_2baaaaaaaab : Cert.bounded ad 63 11 [4,11,15,18,49,20,21,46,26,14,17,37,29,40,22,45,70,61,59,55,48,3,67,33,35,39,44,10] = true := by decide +kernel

private theorem cap_2baaaaaaaa : Cert.bounded ad 64 12 [30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] = true := 
  combine 30 [4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] 63 11 cap_2baaaaaaaaa cap_2baaaaaaaab

private theorem cap_2baaaaaaab : Cert.bounded ad 64 11 [30,4,11,15,18,16,49,46,42,26,14,17,37,29,40,22,70,59,55,23,48,3,67,62,58,35,39,10] = true := by decide +kernel

private theorem cap_2baaaaaaa : Cert.bounded ad 65 12 [12,30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] = true := 
  combine 12 [30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] 64 11 cap_2baaaaaaaa cap_2baaaaaaab

private theorem cap_2baaaaaab : Cert.bounded ad 65 11 [12,30,4,11,15,18,16,49,20,46,42,26,14,17,37,29,40,22,23,48,3,33,62,54,35,39,44,10] = true := by decide +kernel

private theorem cap_2baaaaaa : Cert.bounded ad 66 12 [9,12,30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] = true := 
  combine 9 [12,30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] 65 11 cap_2baaaaaaa cap_2baaaaaab

private theorem cap_2baaaaab : Cert.bounded ad 66 11 [9,12,30,4,18,16,49,20,21,46,42,26,17,29,40,22,45,70,61,59,23,48,67,33,62,58,54,35,39,44,10] = true := by decide +kernel

private theorem cap_2baaaaa : Cert.bounded ad 67 12 [34,9,12,30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] = true := 
  combine 34 [9,12,30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] 66 11 cap_2baaaaaa cap_2baaaaab

private theorem cap_2baaaab : Cert.bounded ad 67 11 [34,9,12,30,4,11,15,16,21,46,42,26,14,17,29,22,70,61,59,55,23,48,3,67,33,58,54,44,10] = true := by decide +kernel

private theorem cap_2baaaa : Cert.bounded ad 68 12 [8,34,9,12,30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] = true := 
  combine 8 [34,9,12,30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] 67 11 cap_2baaaaa cap_2baaaab

private theorem cap_2baaab : Cert.bounded ad 68 11 [8,34,9,12,4,11,18,16,20,21,46,42,26,14,17,29,40,22,45,70,59,23,3,67,62,58,54,39,10] = true := by decide +kernel

private theorem cap_2baaa : Cert.bounded ad 69 12 [6,8,34,9,12,30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] = true := 
  combine 6 [8,34,9,12,30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] 68 11 cap_2baaaa cap_2baaab

private theorem cap_2baab : Cert.bounded ad 69 11 [6,8,34,9,12,30,4,11,15,16,49,46,42,26,14,17,37,29,40,70,61,59,55,48,67,33,62,58,54,39] = true := by decide +kernel

private theorem cap_2baa : Cert.bounded ad 70 12 [53,6,8,34,9,12,30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] = true := 
  combine 53 [6,8,34,9,12,30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] 69 11 cap_2baaa cap_2baab

private theorem cap_2bab : Cert.bounded ad 70 11 [53,6,8,34,9,12,30,4,11,15,16,49,20,21,42,14,17,29,40,45,61,55,23,48,3,67,33,58,54,35,39] = true := by decide +kernel

private theorem cap_2ba : Cert.bounded ad 71 12 [7,53,6,8,34,9,12,30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] = true := 
  combine 7 [53,6,8,34,9,12,30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] 70 11 cap_2baa cap_2bab

private theorem cap_2bba : Cert.bounded ad 70 11 [53,6,8,34,12,30,11,15,18,16,49,20,21,42,26,14,37,29,40,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] = true := by decide +kernel

private theorem cap_2bbb : Cert.bounded ad 70 10 [53,6,8,34,12,30,11,15,16,49,20,21,42,14,29,40,45,61,55,23,48,3,67,33,58,35] = true := by decide +kernel

private theorem cap_2bb : Cert.bounded ad 71 11 [7,53,6,8,34,12,30,11,15,18,16,49,20,21,42,26,14,37,29,40,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] = true := 
  combine 7 [53,6,8,34,12,30,11,15,18,16,49,20,21,42,26,14,37,29,40,45,70,61,59,55,23,48,3,67,33,62,58,35,44,10] 70 10 cap_2bba cap_2bbb

private theorem cap_2b : Cert.bounded ad 72 12 [31,7,53,6,8,34,9,12,30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] = true := 
  combine 31 [7,53,6,8,34,9,12,30,4,11,15,18,16,49,20,21,46,42,26,14,17,37,29,40,22,45,70,61,59,55,23,48,3,67,33,62,58,54,35,39,44,10] 71 11 cap_2ba cap_2bb

theorem cap_2 : Cert.bounded ad 73 13 (adTail 2) = true := 
  combine 13 [31,7,53,6,8,28,34,43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10] 72 12 cap_2a cap_2b

end E151Witness73
#print axioms E151Witness73.cap_2
