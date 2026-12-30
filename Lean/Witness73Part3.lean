import Witness73Base
namespace E151Witness73
open E151Witness46
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

private theorem cap_3aaaaaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 48 13 [48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 48 12 [48,40,23,10,39,19,29,32,64,59,61,62,11,63,37,66,36,50,47,54,25,69,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 49 13 [26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 26 [48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 48 12 cap_3aaaaaaaaaaaaaaaaaaaaaaaaa cap_3aaaaaaaaaaaaaaaaaaaaaaaab

private theorem cap_3aaaaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 49 12 [26,48,40,23,10,39,19,29,32,45,64,59,61,35,11,63,37,66,55,65,47,69,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 50 13 [5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 5 [26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 49 12 cap_3aaaaaaaaaaaaaaaaaaaaaaaa cap_3aaaaaaaaaaaaaaaaaaaaaaab

private theorem cap_3aaaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 50 12 [5,48,40,23,10,39,19,32,45,64,59,61,62,35,11,63,66,36,55,65,47,54,25,69,51,60] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 51 13 [67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 67 [5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 50 12 cap_3aaaaaaaaaaaaaaaaaaaaaaa cap_3aaaaaaaaaaaaaaaaaaaaaab

private theorem cap_3aaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 51 12 [67,5,26,48,40,23,10,29,45,64,59,61,62,35,11,63,37,66,55,50,65,47,54,69,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 52 13 [70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 70 [67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 51 12 cap_3aaaaaaaaaaaaaaaaaaaaaa cap_3aaaaaaaaaaaaaaaaaaaaab

private theorem cap_3aaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 52 12 [70,5,26,40,23,10,39,19,29,32,45,64,61,62,35,11,63,37,66,50,47,54,25,51,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 53 13 [20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 20 [70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 52 12 cap_3aaaaaaaaaaaaaaaaaaaaa cap_3aaaaaaaaaaaaaaaaaaaab

private theorem cap_3aaaaaaaaaaaaaaaaaaab : Cert.bounded ad 53 12 [20,70,67,5,26,48,40,23,39,19,29,45,64,59,61,62,11,63,37,55,50,65,47,54,25,69,57,60] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaaaaaaaa : Cert.bounded ad 54 13 [14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 14 [20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 53 12 cap_3aaaaaaaaaaaaaaaaaaaa cap_3aaaaaaaaaaaaaaaaaaab

private theorem cap_3aaaaaaaaaaaaaaaaaab : Cert.bounded ad 54 12 [14,20,67,5,26,48,40,23,10,39,19,29,32,45,59,61,62,35,63,37,36,55,50,47,54,25,69,51,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaaaaaaa : Cert.bounded ad 55 13 [33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 33 [14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 54 12 cap_3aaaaaaaaaaaaaaaaaaa cap_3aaaaaaaaaaaaaaaaaab

private theorem cap_3aaaaaaaaaaaaaaaaab : Cert.bounded ad 55 12 [33,14,20,70,67,5,26,48,40,23,10,39,32,45,59,61,62,35,63,37,66,55,50,65,47,54,25,51,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaaaaaa : Cert.bounded ad 56 13 [44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 44 [33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 55 12 cap_3aaaaaaaaaaaaaaaaaa cap_3aaaaaaaaaaaaaaaaab

private theorem cap_3aaaaaaaaaaaaaaaab : Cert.bounded ad 56 12 [44,33,14,20,70,67,5,26,48,10,19,29,32,64,61,35,11,63,37,66,36,55,50,65,47,25,69,51,57,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaaaaa : Cert.bounded ad 57 13 [15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 15 [44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 56 12 cap_3aaaaaaaaaaaaaaaaa cap_3aaaaaaaaaaaaaaaab

private theorem cap_3aaaaaaaaaaaaaaab : Cert.bounded ad 57 12 [15,44,33,14,70,67,48,23,10,39,19,29,45,64,59,61,62,35,11,63,66,36,55,50,65,54,25,69,51,57,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaaaa : Cert.bounded ad 58 13 [58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 58 [15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 57 12 cap_3aaaaaaaaaaaaaaaa cap_3aaaaaaaaaaaaaaab

private theorem cap_3aaaaaaaaaaaaaab : Cert.bounded ad 58 12 [58,15,44,33,14,20,70,67,5,26,48,40,23,10,29,32,45,64,59,61,62,35,11,37,66,36,55,50,65,25,51,60] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaaa : Cert.bounded ad 59 13 [31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 31 [58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 58 12 cap_3aaaaaaaaaaaaaaa cap_3aaaaaaaaaaaaaab

private theorem cap_3aaaaaaaaaaaaabaa : Cert.bounded ad 57 12 [15,44,33,14,20,70,67,5,26,23,10,19,29,32,45,64,59,61,35,11,63,66,55,50,65,47,54,25,51,57,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaabab : Cert.bounded ad 57 11 [15,44,33,14,70,67,23,10,19,29,45,64,59,61,35,11,63,66,55,50,65,54,25,51,57,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaaba : Cert.bounded ad 58 12 [58,15,44,33,14,20,70,67,5,26,23,10,19,29,32,45,64,59,61,35,11,63,66,55,50,65,47,54,25,51,57,22] = true := 
  combine 58 [15,44,33,14,20,70,67,5,26,23,10,19,29,32,45,64,59,61,35,11,63,66,55,50,65,47,54,25,51,57,22] 57 11 cap_3aaaaaaaaaaaaabaa cap_3aaaaaaaaaaaaabab

private theorem cap_3aaaaaaaaaaaaabb : Cert.bounded ad 58 11 [58,15,44,33,14,20,70,67,5,26,23,10,29,32,45,64,59,61,35,11,66,55,50,65,25,51] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaab : Cert.bounded ad 59 12 [31,58,15,44,33,14,20,70,67,5,26,23,10,19,29,32,45,64,59,61,35,11,63,66,55,50,65,47,54,25,51,57,22] = true := 
  combine 31 [58,15,44,33,14,20,70,67,5,26,23,10,19,29,32,45,64,59,61,35,11,63,66,55,50,65,47,54,25,51,57,22] 58 11 cap_3aaaaaaaaaaaaaba cap_3aaaaaaaaaaaaabb

private theorem cap_3aaaaaaaaaaaaa : Cert.bounded ad 60 13 [21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 21 [31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 59 12 cap_3aaaaaaaaaaaaaa cap_3aaaaaaaaaaaaab

private theorem cap_3aaaaaaaaaaaabaaa : Cert.bounded ad 57 12 [15,44,33,14,20,70,67,26,48,40,23,10,39,29,45,59,61,62,35,11,37,66,36,55,50,65,54,25,51,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaabaab : Cert.bounded ad 57 11 [15,44,33,14,70,67,48,23,10,39,29,45,59,61,62,35,11,66,36,55,50,65,54,25,51,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaabaa : Cert.bounded ad 58 12 [58,15,44,33,14,20,70,67,26,48,40,23,10,39,29,45,59,61,62,35,11,37,66,36,55,50,65,54,25,51,60,22] = true := 
  combine 58 [15,44,33,14,20,70,67,26,48,40,23,10,39,29,45,59,61,62,35,11,37,66,36,55,50,65,54,25,51,60,22] 57 11 cap_3aaaaaaaaaaaabaaa cap_3aaaaaaaaaaaabaab

private theorem cap_3aaaaaaaaaaaabab : Cert.bounded ad 58 11 [58,15,44,33,14,20,70,67,26,48,40,23,10,29,45,59,61,62,35,11,37,66,36,55,50,65,25,51,60] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaaba : Cert.bounded ad 59 12 [31,58,15,44,33,14,20,70,67,26,48,40,23,10,39,29,45,59,61,62,35,11,37,66,36,55,50,65,54,25,51,60,22] = true := 
  combine 31 [58,15,44,33,14,20,70,67,26,48,40,23,10,39,29,45,59,61,62,35,11,37,66,36,55,50,65,54,25,51,60,22] 58 11 cap_3aaaaaaaaaaaabaa cap_3aaaaaaaaaaaabab

private theorem cap_3aaaaaaaaaaaabb : Cert.bounded ad 59 11 [31,58,15,44,33,14,20,70,67,26,23,10,29,45,59,61,35,11,66,55,50,65,54,25,51,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaab : Cert.bounded ad 60 12 [21,31,58,15,44,33,14,20,70,67,26,48,40,23,10,39,29,45,59,61,62,35,11,37,66,36,55,50,65,54,25,51,60,22] = true := 
  combine 21 [31,58,15,44,33,14,20,70,67,26,48,40,23,10,39,29,45,59,61,62,35,11,37,66,36,55,50,65,54,25,51,60,22] 59 11 cap_3aaaaaaaaaaaaba cap_3aaaaaaaaaaaabb

private theorem cap_3aaaaaaaaaaaa : Cert.bounded ad 61 13 [13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 13 [21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 60 12 cap_3aaaaaaaaaaaaa cap_3aaaaaaaaaaaab

private theorem cap_3aaaaaaaaaaabaa : Cert.bounded ad 59 12 [31,58,15,44,14,20,70,67,5,26,40,23,10,39,19,32,45,64,59,62,35,11,63,37,66,55,65,25,51,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaabab : Cert.bounded ad 59 11 [31,58,15,44,14,20,70,67,5,26,23,10,19,32,45,64,59,35,11,63,66,55,65,25,51,57,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaaba : Cert.bounded ad 60 12 [21,31,58,15,44,14,20,70,67,5,26,40,23,10,39,19,32,45,64,59,62,35,11,63,37,66,55,65,25,51,57,60,22] = true := 
  combine 21 [31,58,15,44,14,20,70,67,5,26,40,23,10,39,19,32,45,64,59,62,35,11,63,37,66,55,65,25,51,57,60,22] 59 11 cap_3aaaaaaaaaaabaa cap_3aaaaaaaaaaabab

private theorem cap_3aaaaaaaaaaabb : Cert.bounded ad 60 11 [21,31,58,15,44,14,20,70,67,26,40,23,10,39,45,59,62,35,11,37,66,55,65,25,51,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaab : Cert.bounded ad 61 12 [13,21,31,58,15,44,14,20,70,67,5,26,40,23,10,39,19,32,45,64,59,62,35,11,63,37,66,55,65,25,51,57,60,22] = true := 
  combine 13 [21,31,58,15,44,14,20,70,67,5,26,40,23,10,39,19,32,45,64,59,62,35,11,63,37,66,55,65,25,51,57,60,22] 60 11 cap_3aaaaaaaaaaaba cap_3aaaaaaaaaaabb

private theorem cap_3aaaaaaaaaaa : Cert.bounded ad 62 13 [18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 18 [13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 61 12 cap_3aaaaaaaaaaaa cap_3aaaaaaaaaaab

private theorem cap_3aaaaaaaaaabaaaa : Cert.bounded ad 58 12 [15,44,33,14,20,70,67,5,26,48,40,10,39,29,32,45,59,61,35,11,37,66,36,55,50,65,47,25,51,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaabaaab : Cert.bounded ad 58 11 [15,44,33,14,20,70,67,5,26,48,40,10,29,32,45,59,61,35,11,37,66,36,55,50,65,25,51,60] = true := by decide +kernel

private theorem cap_3aaaaaaaaaabaaa : Cert.bounded ad 59 12 [31,15,44,33,14,20,70,67,5,26,48,40,10,39,29,32,45,59,61,35,11,37,66,36,55,50,65,47,25,51,60,22] = true := 
  combine 31 [15,44,33,14,20,70,67,5,26,48,40,10,39,29,32,45,59,61,35,11,37,66,36,55,50,65,47,25,51,60,22] 58 11 cap_3aaaaaaaaaabaaaa cap_3aaaaaaaaaabaaab

private theorem cap_3aaaaaaaaaabaab : Cert.bounded ad 59 11 [31,15,44,33,14,20,70,67,5,26,10,29,32,45,59,61,35,11,66,55,50,65,47,25,51,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaabaa : Cert.bounded ad 60 12 [21,31,15,44,33,14,20,70,67,5,26,48,40,10,39,29,32,45,59,61,35,11,37,66,36,55,50,65,47,25,51,60,22] = true := 
  combine 21 [31,15,44,33,14,20,70,67,5,26,48,40,10,39,29,32,45,59,61,35,11,37,66,36,55,50,65,47,25,51,60,22] 59 11 cap_3aaaaaaaaaabaaa cap_3aaaaaaaaaabaab

private theorem cap_3aaaaaaaaaabab : Cert.bounded ad 60 11 [21,31,15,44,33,14,20,70,67,26,48,40,10,39,29,45,59,61,35,11,37,66,36,55,50,65,25,51,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaaba : Cert.bounded ad 61 12 [13,21,31,15,44,33,14,20,70,67,5,26,48,40,10,39,29,32,45,59,61,35,11,37,66,36,55,50,65,47,25,51,60,22] = true := 
  combine 13 [21,31,15,44,33,14,20,70,67,5,26,48,40,10,39,29,32,45,59,61,35,11,37,66,36,55,50,65,47,25,51,60,22] 60 11 cap_3aaaaaaaaaabaa cap_3aaaaaaaaaabab

private theorem cap_3aaaaaaaaaabb : Cert.bounded ad 61 11 [13,21,31,15,44,14,20,70,67,5,26,40,10,39,32,45,59,35,11,37,66,55,65,25,51,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaab : Cert.bounded ad 62 12 [18,13,21,31,15,44,33,14,20,70,67,5,26,48,40,10,39,29,32,45,59,61,35,11,37,66,36,55,50,65,47,25,51,60,22] = true := 
  combine 18 [13,21,31,15,44,33,14,20,70,67,5,26,48,40,10,39,29,32,45,59,61,35,11,37,66,36,55,50,65,47,25,51,60,22] 61 11 cap_3aaaaaaaaaaba cap_3aaaaaaaaaabb

private theorem cap_3aaaaaaaaaa : Cert.bounded ad 63 13 [30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 30 [18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 62 12 cap_3aaaaaaaaaaa cap_3aaaaaaaaaab

private theorem cap_3aaaaaaaaabaa : Cert.bounded ad 61 12 [13,21,31,58,15,44,33,14,20,5,26,23,39,19,29,32,45,64,59,62,35,11,37,66,36,55,50,65,25,51,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaabab : Cert.bounded ad 61 11 [13,21,31,58,15,44,14,20,5,26,23,39,19,32,45,64,59,62,35,11,37,66,55,65,25,51,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaaba : Cert.bounded ad 62 12 [18,13,21,31,58,15,44,33,14,20,5,26,23,39,19,29,32,45,64,59,62,35,11,37,66,36,55,50,65,25,51,57,60,22] = true := 
  combine 18 [13,21,31,58,15,44,33,14,20,5,26,23,39,19,29,32,45,64,59,62,35,11,37,66,36,55,50,65,25,51,57,60,22] 61 11 cap_3aaaaaaaaabaa cap_3aaaaaaaaabab

private theorem cap_3aaaaaaaaabb : Cert.bounded ad 62 11 [18,13,21,31,15,44,33,14,20,5,26,39,29,32,45,59,35,11,37,66,36,55,50,65,25,51,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaab : Cert.bounded ad 63 12 [30,18,13,21,31,58,15,44,33,14,20,5,26,23,39,19,29,32,45,64,59,62,35,11,37,66,36,55,50,65,25,51,57,60,22] = true := 
  combine 30 [18,13,21,31,58,15,44,33,14,20,5,26,23,39,19,29,32,45,64,59,62,35,11,37,66,36,55,50,65,25,51,57,60,22] 62 11 cap_3aaaaaaaaaba cap_3aaaaaaaaabb

private theorem cap_3aaaaaaaaa : Cert.bounded ad 64 13 [27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 27 [30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 63 12 cap_3aaaaaaaaaa cap_3aaaaaaaaab

private theorem cap_3aaaaaaaabaaaa : Cert.bounded ad 60 12 [21,31,15,44,14,20,70,5,26,48,40,23,29,32,64,61,35,11,63,37,66,36,50,65,47,54,25,69,51,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaabaaab : Cert.bounded ad 60 11 [21,31,15,44,14,20,70,26,48,40,23,29,61,35,11,37,66,36,50,65,54,25,51,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaabaaa : Cert.bounded ad 61 12 [13,21,31,15,44,14,20,70,5,26,48,40,23,29,32,64,61,35,11,63,37,66,36,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 13 [21,31,15,44,14,20,70,5,26,48,40,23,29,32,64,61,35,11,63,37,66,36,50,65,47,54,25,69,51,57,60,22] 60 11 cap_3aaaaaaaabaaaa cap_3aaaaaaaabaaab

private theorem cap_3aaaaaaaabaab : Cert.bounded ad 61 11 [13,21,31,15,44,14,20,70,5,26,40,23,32,64,35,11,63,37,66,65,25,51,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaabaa : Cert.bounded ad 62 12 [18,13,21,31,15,44,14,20,70,5,26,48,40,23,29,32,64,61,35,11,63,37,66,36,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 18 [13,21,31,15,44,14,20,70,5,26,48,40,23,29,32,64,61,35,11,63,37,66,36,50,65,47,54,25,69,51,57,60,22] 61 11 cap_3aaaaaaaabaaa cap_3aaaaaaaabaab

private theorem cap_3aaaaaaaabab : Cert.bounded ad 62 11 [18,13,21,31,15,44,14,20,70,5,26,48,40,29,32,61,35,11,37,66,36,50,65,47,25,51,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaaba : Cert.bounded ad 63 12 [30,18,13,21,31,15,44,14,20,70,5,26,48,40,23,29,32,64,61,35,11,63,37,66,36,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 30 [18,13,21,31,15,44,14,20,70,5,26,48,40,23,29,32,64,61,35,11,63,37,66,36,50,65,47,54,25,69,51,57,60,22] 62 11 cap_3aaaaaaaabaa cap_3aaaaaaaabab

private theorem cap_3aaaaaaaabb : Cert.bounded ad 63 11 [30,18,13,21,31,15,44,14,20,5,26,23,29,32,64,35,11,37,66,36,50,65,25,51,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaaab : Cert.bounded ad 64 12 [27,30,18,13,21,31,15,44,14,20,70,5,26,48,40,23,29,32,64,61,35,11,63,37,66,36,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 27 [30,18,13,21,31,15,44,14,20,70,5,26,48,40,23,29,32,64,61,35,11,63,37,66,36,50,65,47,54,25,69,51,57,60,22] 63 11 cap_3aaaaaaaaba cap_3aaaaaaaabb

private theorem cap_3aaaaaaaa : Cert.bounded ad 65 13 [24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 24 [27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 64 12 cap_3aaaaaaaaa cap_3aaaaaaaab

private theorem cap_3aaaaaaabaaaaa : Cert.bounded ad 60 12 [31,58,15,44,33,14,20,70,26,48,40,23,10,19,29,64,61,62,35,11,63,37,66,36,50,54,25,69,51,57,22] = true := by decide +kernel

private theorem cap_3aaaaaaabaaaab : Cert.bounded ad 60 11 [31,58,15,44,33,14,20,70,26,23,10,19,29,64,61,35,11,63,66,50,54,25,51,57,22] = true := by decide +kernel

private theorem cap_3aaaaaaabaaaa : Cert.bounded ad 61 12 [21,31,58,15,44,33,14,20,70,26,48,40,23,10,19,29,64,61,62,35,11,63,37,66,36,50,54,25,69,51,57,22] = true := 
  combine 21 [31,58,15,44,33,14,20,70,26,48,40,23,10,19,29,64,61,62,35,11,63,37,66,36,50,54,25,69,51,57,22] 60 11 cap_3aaaaaaabaaaaa cap_3aaaaaaabaaaab

private theorem cap_3aaaaaaabaaab : Cert.bounded ad 61 11 [21,31,58,15,44,33,14,20,70,26,48,40,23,10,29,61,62,35,11,37,66,36,50,54,25,51,22] = true := by decide +kernel

private theorem cap_3aaaaaaabaaa : Cert.bounded ad 62 12 [13,21,31,58,15,44,33,14,20,70,26,48,40,23,10,19,29,64,61,62,35,11,63,37,66,36,50,54,25,69,51,57,22] = true := 
  combine 13 [21,31,58,15,44,33,14,20,70,26,48,40,23,10,19,29,64,61,62,35,11,63,37,66,36,50,54,25,69,51,57,22] 61 11 cap_3aaaaaaabaaaa cap_3aaaaaaabaaab

private theorem cap_3aaaaaaabaab : Cert.bounded ad 62 11 [13,21,31,58,15,44,14,20,70,26,40,23,10,19,64,62,35,11,63,37,66,25,51,57,22] = true := by decide +kernel

private theorem cap_3aaaaaaabaa : Cert.bounded ad 63 12 [18,13,21,31,58,15,44,33,14,20,70,26,48,40,23,10,19,29,64,61,62,35,11,63,37,66,36,50,54,25,69,51,57,22] = true := 
  combine 18 [13,21,31,58,15,44,33,14,20,70,26,48,40,23,10,19,29,64,61,62,35,11,63,37,66,36,50,54,25,69,51,57,22] 62 11 cap_3aaaaaaabaaa cap_3aaaaaaabaab

private theorem cap_3aaaaaaabab : Cert.bounded ad 63 11 [18,13,21,31,58,15,44,33,14,20,26,23,19,29,64,62,35,11,37,66,36,50,25,51,57,22] = true := by decide +kernel

private theorem cap_3aaaaaaaba : Cert.bounded ad 64 12 [27,18,13,21,31,58,15,44,33,14,20,70,26,48,40,23,10,19,29,64,61,62,35,11,63,37,66,36,50,54,25,69,51,57,22] = true := 
  combine 27 [18,13,21,31,58,15,44,33,14,20,70,26,48,40,23,10,19,29,64,61,62,35,11,63,37,66,36,50,54,25,69,51,57,22] 63 11 cap_3aaaaaaabaa cap_3aaaaaaabab

private theorem cap_3aaaaaaabb : Cert.bounded ad 64 11 [27,18,13,21,31,15,44,14,20,70,26,48,40,23,29,64,61,35,11,63,37,66,36,50,54,25,69,51,57,22] = true := by decide +kernel

private theorem cap_3aaaaaaab : Cert.bounded ad 65 12 [24,27,18,13,21,31,58,15,44,33,14,20,70,26,48,40,23,10,19,29,64,61,62,35,11,63,37,66,36,50,54,25,69,51,57,22] = true := 
  combine 24 [27,18,13,21,31,58,15,44,33,14,20,70,26,48,40,23,10,19,29,64,61,62,35,11,63,37,66,36,50,54,25,69,51,57,22] 64 11 cap_3aaaaaaaba cap_3aaaaaaabb

private theorem cap_3aaaaaaa : Cert.bounded ad 66 13 [16,24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 16 [24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 65 12 cap_3aaaaaaaa cap_3aaaaaaab

private theorem cap_3aaaaaabaaaaaa : Cert.bounded ad 60 12 [21,58,15,44,33,14,20,70,5,26,48,23,39,19,29,45,59,62,35,11,63,37,55,50,65,47,54,69,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaaabaaaaab : Cert.bounded ad 60 11 [21,58,15,44,33,14,20,70,26,48,23,39,29,45,59,62,35,11,37,55,50,65,54,60,22] = true := by decide +kernel

private theorem cap_3aaaaaabaaaaa : Cert.bounded ad 61 12 [13,21,58,15,44,33,14,20,70,5,26,48,23,39,19,29,45,59,62,35,11,63,37,55,50,65,47,54,69,57,60,22] = true := 
  combine 13 [21,58,15,44,33,14,20,70,5,26,48,23,39,19,29,45,59,62,35,11,63,37,55,50,65,47,54,69,57,60,22] 60 11 cap_3aaaaaabaaaaaa cap_3aaaaaabaaaaab

private theorem cap_3aaaaaabaaaab : Cert.bounded ad 61 11 [13,21,58,15,44,14,20,70,5,26,23,39,19,45,59,62,35,11,63,37,55,65,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaaabaaaa : Cert.bounded ad 62 12 [18,13,21,58,15,44,33,14,20,70,5,26,48,23,39,19,29,45,59,62,35,11,63,37,55,50,65,47,54,69,57,60,22] = true := 
  combine 18 [13,21,58,15,44,33,14,20,70,5,26,48,23,39,19,29,45,59,62,35,11,63,37,55,50,65,47,54,69,57,60,22] 61 11 cap_3aaaaaabaaaaa cap_3aaaaaabaaaab

private theorem cap_3aaaaaabaaab : Cert.bounded ad 62 11 [18,13,21,15,44,33,14,20,70,5,26,48,39,29,45,59,35,11,37,55,50,65,47,60,22] = true := by decide +kernel

private theorem cap_3aaaaaabaaa : Cert.bounded ad 63 12 [30,18,13,21,58,15,44,33,14,20,70,5,26,48,23,39,19,29,45,59,62,35,11,63,37,55,50,65,47,54,69,57,60,22] = true := 
  combine 30 [18,13,21,58,15,44,33,14,20,70,5,26,48,23,39,19,29,45,59,62,35,11,63,37,55,50,65,47,54,69,57,60,22] 62 11 cap_3aaaaaabaaaa cap_3aaaaaabaaab

private theorem cap_3aaaaaabaab : Cert.bounded ad 63 11 [30,18,13,21,58,15,44,33,14,20,5,26,23,39,19,29,45,59,62,35,11,37,55,50,65,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaaabaa : Cert.bounded ad 64 12 [27,30,18,13,21,58,15,44,33,14,20,70,5,26,48,23,39,19,29,45,59,62,35,11,63,37,55,50,65,47,54,69,57,60,22] = true := 
  combine 27 [30,18,13,21,58,15,44,33,14,20,70,5,26,48,23,39,19,29,45,59,62,35,11,63,37,55,50,65,47,54,69,57,60,22] 63 11 cap_3aaaaaabaaa cap_3aaaaaabaab

private theorem cap_3aaaaaabab : Cert.bounded ad 64 11 [27,30,18,13,21,15,44,14,20,70,5,26,48,23,29,35,11,63,37,50,65,47,54,69,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaaaba : Cert.bounded ad 65 12 [24,27,30,18,13,21,58,15,44,33,14,20,70,5,26,48,23,39,19,29,45,59,62,35,11,63,37,55,50,65,47,54,69,57,60,22] = true := 
  combine 24 [27,30,18,13,21,58,15,44,33,14,20,70,5,26,48,23,39,19,29,45,59,62,35,11,63,37,55,50,65,47,54,69,57,60,22] 64 11 cap_3aaaaaabaa cap_3aaaaaabab

private theorem cap_3aaaaaabb : Cert.bounded ad 65 11 [24,27,18,13,21,58,15,44,33,14,20,70,26,48,23,19,29,62,35,11,63,37,50,54,69,57,22] = true := by decide +kernel

private theorem cap_3aaaaaab : Cert.bounded ad 66 12 [16,24,27,30,18,13,21,58,15,44,33,14,20,70,5,26,48,23,39,19,29,45,59,62,35,11,63,37,55,50,65,47,54,69,57,60,22] = true := 
  combine 16 [24,27,30,18,13,21,58,15,44,33,14,20,70,5,26,48,23,39,19,29,45,59,62,35,11,63,37,55,50,65,47,54,69,57,60,22] 65 11 cap_3aaaaaaba cap_3aaaaaabb

private theorem cap_3aaaaaa : Cert.bounded ad 67 13 [17,16,24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 17 [16,24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 66 12 cap_3aaaaaaa cap_3aaaaaab

private theorem cap_3aaaaabaaaaaa : Cert.bounded ad 61 12 [13,31,58,15,14,70,67,5,26,48,40,23,10,39,19,29,32,64,59,62,35,11,37,66,36,55,65,25,69,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaabaaaaab : Cert.bounded ad 61 11 [13,31,58,15,14,70,67,5,26,40,23,10,39,19,32,64,59,62,35,11,37,66,55,65,25,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaabaaaaa : Cert.bounded ad 62 12 [18,13,31,58,15,14,70,67,5,26,48,40,23,10,39,19,29,32,64,59,62,35,11,37,66,36,55,65,25,69,57,60,22] = true := 
  combine 18 [13,31,58,15,14,70,67,5,26,48,40,23,10,39,19,29,32,64,59,62,35,11,37,66,36,55,65,25,69,57,60,22] 61 11 cap_3aaaaabaaaaaa cap_3aaaaabaaaaab

private theorem cap_3aaaaabaaaab : Cert.bounded ad 62 11 [18,13,31,15,14,70,67,5,26,48,40,10,39,29,32,59,35,11,37,66,36,55,65,25,60,22] = true := by decide +kernel

private theorem cap_3aaaaabaaaa : Cert.bounded ad 63 12 [30,18,13,31,58,15,14,70,67,5,26,48,40,23,10,39,19,29,32,64,59,62,35,11,37,66,36,55,65,25,69,57,60,22] = true := 
  combine 30 [18,13,31,58,15,14,70,67,5,26,48,40,23,10,39,19,29,32,64,59,62,35,11,37,66,36,55,65,25,69,57,60,22] 62 11 cap_3aaaaabaaaaa cap_3aaaaabaaaab

private theorem cap_3aaaaabaaab : Cert.bounded ad 63 11 [30,18,13,31,58,15,14,5,26,23,39,19,29,32,64,59,62,35,11,37,66,36,55,65,25,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaabaaa : Cert.bounded ad 64 12 [27,30,18,13,31,58,15,14,70,67,5,26,48,40,23,10,39,19,29,32,64,59,62,35,11,37,66,36,55,65,25,69,57,60,22] = true := 
  combine 27 [30,18,13,31,58,15,14,70,67,5,26,48,40,23,10,39,19,29,32,64,59,62,35,11,37,66,36,55,65,25,69,57,60,22] 63 11 cap_3aaaaabaaaa cap_3aaaaabaaab

private theorem cap_3aaaaabaab : Cert.bounded ad 64 11 [27,30,18,13,31,15,14,70,5,26,48,40,23,29,32,64,35,11,37,66,36,65,25,69,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaabaa : Cert.bounded ad 65 12 [24,27,30,18,13,31,58,15,14,70,67,5,26,48,40,23,10,39,19,29,32,64,59,62,35,11,37,66,36,55,65,25,69,57,60,22] = true := 
  combine 24 [27,30,18,13,31,58,15,14,70,67,5,26,48,40,23,10,39,19,29,32,64,59,62,35,11,37,66,36,55,65,25,69,57,60,22] 64 11 cap_3aaaaabaaa cap_3aaaaabaab

private theorem cap_3aaaaabab : Cert.bounded ad 65 11 [24,27,18,13,31,58,15,14,70,26,48,40,23,10,19,29,64,62,35,11,37,66,36,25,69,57,22] = true := by decide +kernel

private theorem cap_3aaaaaba : Cert.bounded ad 66 12 [16,24,27,30,18,13,31,58,15,14,70,67,5,26,48,40,23,10,39,19,29,32,64,59,62,35,11,37,66,36,55,65,25,69,57,60,22] = true := 
  combine 16 [24,27,30,18,13,31,58,15,14,70,67,5,26,48,40,23,10,39,19,29,32,64,59,62,35,11,37,66,36,55,65,25,69,57,60,22] 65 11 cap_3aaaaabaa cap_3aaaaabab

private theorem cap_3aaaaabb : Cert.bounded ad 66 11 [16,24,27,30,18,13,58,15,14,70,5,26,48,23,39,19,29,59,62,35,11,37,55,65,69,57,60,22] = true := by decide +kernel

private theorem cap_3aaaaab : Cert.bounded ad 67 12 [17,16,24,27,30,18,13,31,58,15,14,70,67,5,26,48,40,23,10,39,19,29,32,64,59,62,35,11,37,66,36,55,65,25,69,57,60,22] = true := 
  combine 17 [16,24,27,30,18,13,31,58,15,14,70,67,5,26,48,40,23,10,39,19,29,32,64,59,62,35,11,37,66,36,55,65,25,69,57,60,22] 66 11 cap_3aaaaaba cap_3aaaaabb

private theorem cap_3aaaaa : Cert.bounded ad 68 13 [12,17,16,24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 12 [17,16,24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 67 12 cap_3aaaaaa cap_3aaaaab

private theorem cap_3aaaabaaaaaaa : Cert.bounded ad 61 12 [21,31,58,15,44,33,14,70,67,5,26,48,23,10,19,29,32,64,59,61,11,66,36,55,50,65,47,54,25,69,57,22] = true := by decide +kernel

private theorem cap_3aaaabaaaaaab : Cert.bounded ad 61 11 [21,31,58,15,44,33,14,70,67,26,48,23,10,29,59,61,11,66,36,55,50,65,54,25,22] = true := by decide +kernel

private theorem cap_3aaaabaaaaaa : Cert.bounded ad 62 12 [13,21,31,58,15,44,33,14,70,67,5,26,48,23,10,19,29,32,64,59,61,11,66,36,55,50,65,47,54,25,69,57,22] = true := 
  combine 13 [21,31,58,15,44,33,14,70,67,5,26,48,23,10,19,29,32,64,59,61,11,66,36,55,50,65,47,54,25,69,57,22] 61 11 cap_3aaaabaaaaaaa cap_3aaaabaaaaaab

private theorem cap_3aaaabaaaaab : Cert.bounded ad 62 11 [13,21,31,15,44,33,14,70,67,5,26,48,10,29,32,59,61,11,66,36,55,50,65,47,25,22] = true := by decide +kernel

private theorem cap_3aaaabaaaaa : Cert.bounded ad 63 12 [30,13,21,31,58,15,44,33,14,70,67,5,26,48,23,10,19,29,32,64,59,61,11,66,36,55,50,65,47,54,25,69,57,22] = true := 
  combine 30 [13,21,31,58,15,44,33,14,70,67,5,26,48,23,10,19,29,32,64,59,61,11,66,36,55,50,65,47,54,25,69,57,22] 62 11 cap_3aaaabaaaaaa cap_3aaaabaaaaab

private theorem cap_3aaaabaaaab : Cert.bounded ad 63 11 [30,13,21,31,58,15,44,33,14,5,26,23,19,29,32,64,59,11,66,36,55,50,65,25,57,22] = true := by decide +kernel

private theorem cap_3aaaabaaaa : Cert.bounded ad 64 12 [27,30,13,21,31,58,15,44,33,14,70,67,5,26,48,23,10,19,29,32,64,59,61,11,66,36,55,50,65,47,54,25,69,57,22] = true := 
  combine 27 [30,13,21,31,58,15,44,33,14,70,67,5,26,48,23,10,19,29,32,64,59,61,11,66,36,55,50,65,47,54,25,69,57,22] 63 11 cap_3aaaabaaaaa cap_3aaaabaaaab

private theorem cap_3aaaabaaab : Cert.bounded ad 64 11 [27,30,13,21,31,15,44,14,70,5,26,48,23,29,32,64,61,11,66,36,50,65,47,54,25,69,57,22] = true := by decide +kernel

private theorem cap_3aaaabaaa : Cert.bounded ad 65 12 [24,27,30,13,21,31,58,15,44,33,14,70,67,5,26,48,23,10,19,29,32,64,59,61,11,66,36,55,50,65,47,54,25,69,57,22] = true := 
  combine 24 [27,30,13,21,31,58,15,44,33,14,70,67,5,26,48,23,10,19,29,32,64,59,61,11,66,36,55,50,65,47,54,25,69,57,22] 64 11 cap_3aaaabaaaa cap_3aaaabaaab

private theorem cap_3aaaabaab : Cert.bounded ad 65 11 [24,27,13,21,31,58,15,44,33,14,70,26,48,23,10,19,29,64,61,11,66,36,50,54,25,69,57,22] = true := by decide +kernel

private theorem cap_3aaaabaa : Cert.bounded ad 66 12 [16,24,27,30,13,21,31,58,15,44,33,14,70,67,5,26,48,23,10,19,29,32,64,59,61,11,66,36,55,50,65,47,54,25,69,57,22] = true := 
  combine 16 [24,27,30,13,21,31,58,15,44,33,14,70,67,5,26,48,23,10,19,29,32,64,59,61,11,66,36,55,50,65,47,54,25,69,57,22] 65 11 cap_3aaaabaaa cap_3aaaabaab

private theorem cap_3aaaabab : Cert.bounded ad 66 11 [16,24,27,30,13,21,58,15,44,33,14,70,5,26,48,23,19,29,59,11,55,50,65,47,54,69,57,22] = true := by decide +kernel

private theorem cap_3aaaaba : Cert.bounded ad 67 12 [17,16,24,27,30,13,21,31,58,15,44,33,14,70,67,5,26,48,23,10,19,29,32,64,59,61,11,66,36,55,50,65,47,54,25,69,57,22] = true := 
  combine 17 [16,24,27,30,13,21,31,58,15,44,33,14,70,67,5,26,48,23,10,19,29,32,64,59,61,11,66,36,55,50,65,47,54,25,69,57,22] 66 11 cap_3aaaabaa cap_3aaaabab

private theorem cap_3aaaabb : Cert.bounded ad 67 11 [17,16,24,27,30,13,31,58,15,14,70,67,5,26,48,23,10,19,29,32,64,59,11,66,36,55,65,25,69,57,22] = true := by decide +kernel

private theorem cap_3aaaab : Cert.bounded ad 68 12 [12,17,16,24,27,30,13,21,31,58,15,44,33,14,70,67,5,26,48,23,10,19,29,32,64,59,61,11,66,36,55,50,65,47,54,25,69,57,22] = true := 
  combine 12 [17,16,24,27,30,13,21,31,58,15,44,33,14,70,67,5,26,48,23,10,19,29,32,64,59,61,11,66,36,55,50,65,47,54,25,69,57,22] 67 11 cap_3aaaaba cap_3aaaabb

private theorem cap_3aaaa : Cert.bounded ad 69 13 [8,12,17,16,24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 8 [12,17,16,24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 68 12 cap_3aaaaa cap_3aaaab

private theorem cap_3aaabaaaaaaa : Cert.bounded ad 62 12 [13,21,31,58,15,33,14,20,67,5,48,40,23,39,19,29,32,45,64,61,35,11,36,55,50,65,47,54,25,69,51,57,60] = true := by decide +kernel

private theorem cap_3aaabaaaaaab : Cert.bounded ad 62 11 [13,21,31,15,33,14,20,67,5,48,40,39,29,32,45,61,35,11,36,55,50,65,47,25,51,60] = true := by decide +kernel

private theorem cap_3aaabaaaaaa : Cert.bounded ad 63 12 [30,13,21,31,58,15,33,14,20,67,5,48,40,23,39,19,29,32,45,64,61,35,11,36,55,50,65,47,54,25,69,51,57,60] = true := 
  combine 30 [13,21,31,58,15,33,14,20,67,5,48,40,23,39,19,29,32,45,64,61,35,11,36,55,50,65,47,54,25,69,51,57,60] 62 11 cap_3aaabaaaaaaa cap_3aaabaaaaaab

private theorem cap_3aaabaaaaab : Cert.bounded ad 63 11 [30,13,21,31,58,15,33,14,20,5,23,39,19,29,32,45,64,35,11,36,55,50,65,25,51,57,60] = true := by decide +kernel

private theorem cap_3aaabaaaaa : Cert.bounded ad 64 12 [27,30,13,21,31,58,15,33,14,20,67,5,48,40,23,39,19,29,32,45,64,61,35,11,36,55,50,65,47,54,25,69,51,57,60] = true := 
  combine 27 [30,13,21,31,58,15,33,14,20,67,5,48,40,23,39,19,29,32,45,64,61,35,11,36,55,50,65,47,54,25,69,51,57,60] 63 11 cap_3aaabaaaaaa cap_3aaabaaaaab

private theorem cap_3aaabaaaab : Cert.bounded ad 64 11 [27,30,13,21,31,15,14,20,5,48,40,23,29,32,64,61,35,11,36,50,65,47,54,25,69,51,57,60] = true := by decide +kernel

private theorem cap_3aaabaaaa : Cert.bounded ad 65 12 [24,27,30,13,21,31,58,15,33,14,20,67,5,48,40,23,39,19,29,32,45,64,61,35,11,36,55,50,65,47,54,25,69,51,57,60] = true := 
  combine 24 [27,30,13,21,31,58,15,33,14,20,67,5,48,40,23,39,19,29,32,45,64,61,35,11,36,55,50,65,47,54,25,69,51,57,60] 64 11 cap_3aaabaaaaa cap_3aaabaaaab

private theorem cap_3aaabaaab : Cert.bounded ad 65 11 [24,27,13,21,31,58,15,33,14,20,48,40,23,19,29,64,61,35,11,36,50,54,25,69,51,57] = true := by decide +kernel

private theorem cap_3aaabaaa : Cert.bounded ad 66 12 [16,24,27,30,13,21,31,58,15,33,14,20,67,5,48,40,23,39,19,29,32,45,64,61,35,11,36,55,50,65,47,54,25,69,51,57,60] = true := 
  combine 16 [24,27,30,13,21,31,58,15,33,14,20,67,5,48,40,23,39,19,29,32,45,64,61,35,11,36,55,50,65,47,54,25,69,51,57,60] 65 11 cap_3aaabaaaa cap_3aaabaaab

private theorem cap_3aaabaab : Cert.bounded ad 66 11 [16,24,27,30,13,21,58,15,33,14,20,5,48,23,39,19,29,45,35,11,55,50,65,47,54,69,57,60] = true := by decide +kernel

private theorem cap_3aaabaa : Cert.bounded ad 67 12 [17,16,24,27,30,13,21,31,58,15,33,14,20,67,5,48,40,23,39,19,29,32,45,64,61,35,11,36,55,50,65,47,54,25,69,51,57,60] = true := 
  combine 17 [16,24,27,30,13,21,31,58,15,33,14,20,67,5,48,40,23,39,19,29,32,45,64,61,35,11,36,55,50,65,47,54,25,69,51,57,60] 66 11 cap_3aaabaaa cap_3aaabaab

private theorem cap_3aaabab : Cert.bounded ad 67 11 [17,16,24,27,30,13,31,58,15,14,67,5,48,40,23,39,19,29,32,64,35,11,36,55,65,25,69,57,60] = true := by decide +kernel

private theorem cap_3aaaba : Cert.bounded ad 68 12 [12,17,16,24,27,30,13,21,31,58,15,33,14,20,67,5,48,40,23,39,19,29,32,45,64,61,35,11,36,55,50,65,47,54,25,69,51,57,60] = true := 
  combine 12 [17,16,24,27,30,13,21,31,58,15,33,14,20,67,5,48,40,23,39,19,29,32,45,64,61,35,11,36,55,50,65,47,54,25,69,51,57,60] 67 11 cap_3aaabaa cap_3aaabab

private theorem cap_3aaabba : Cert.bounded ad 67 11 [17,16,24,27,30,13,21,31,58,15,33,14,67,5,48,23,19,29,32,64,61,11,36,55,50,65,47,54,25,69,57] = true := by decide +kernel

private theorem cap_3aaabbb : Cert.bounded ad 67 10 [17,16,24,27,30,13,31,58,15,14,67,5,48,23,19,29,32,64,11,36,55,65,25,69,57] = true := by decide +kernel

private theorem cap_3aaabb : Cert.bounded ad 68 11 [12,17,16,24,27,30,13,21,31,58,15,33,14,67,5,48,23,19,29,32,64,61,11,36,55,50,65,47,54,25,69,57] = true := 
  combine 12 [17,16,24,27,30,13,21,31,58,15,33,14,67,5,48,23,19,29,32,64,61,11,36,55,50,65,47,54,25,69,57] 67 10 cap_3aaabba cap_3aaabbb

private theorem cap_3aaab : Cert.bounded ad 69 12 [8,12,17,16,24,27,30,13,21,31,58,15,33,14,20,67,5,48,40,23,39,19,29,32,45,64,61,35,11,36,55,50,65,47,54,25,69,51,57,60] = true := 
  combine 8 [12,17,16,24,27,30,13,21,31,58,15,33,14,20,67,5,48,40,23,39,19,29,32,45,64,61,35,11,36,55,50,65,47,54,25,69,51,57,60] 68 11 cap_3aaaba cap_3aaabb

private theorem cap_3aaa : Cert.bounded ad 70 13 [7,8,12,17,16,24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 7 [8,12,17,16,24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 69 12 cap_3aaaa cap_3aaab

private theorem cap_3aabaaaaaaaa : Cert.bounded ad 62 12 [13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] = true := by decide +kernel

private theorem cap_3aabaaaaaaab : Cert.bounded ad 62 11 [13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,32,45,64,59,62,11,63,66,65,25,57,60,22] = true := by decide +kernel

private theorem cap_3aabaaaaaaa : Cert.bounded ad 63 12 [18,13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] = true := 
  combine 18 [13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] 62 11 cap_3aabaaaaaaaa cap_3aabaaaaaaab

private theorem cap_3aabaaaaaab : Cert.bounded ad 63 11 [18,13,21,31,58,14,20,5,26,23,39,19,29,32,45,64,59,62,11,66,36,65,25,57,60,22] = true := by decide +kernel

private theorem cap_3aabaaaaaa : Cert.bounded ad 64 12 [27,18,13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] = true := 
  combine 27 [18,13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] 63 11 cap_3aabaaaaaaa cap_3aabaaaaaab

private theorem cap_3aabaaaaab : Cert.bounded ad 64 11 [27,18,13,21,31,14,20,70,5,26,40,23,29,32,64,11,63,66,36,65,54,25,69,57,60,22] = true := by decide +kernel

private theorem cap_3aabaaaaa : Cert.bounded ad 65 12 [24,27,18,13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] = true := 
  combine 24 [27,18,13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] 64 11 cap_3aabaaaaaa cap_3aabaaaaab

private theorem cap_3aabaaaab : Cert.bounded ad 65 11 [24,27,18,13,21,31,58,14,20,70,26,40,23,10,19,29,64,62,11,63,66,36,54,25,69,57,22] = true := by decide +kernel

private theorem cap_3aabaaaa : Cert.bounded ad 66 12 [16,24,27,18,13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] = true := 
  combine 16 [24,27,18,13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] 65 11 cap_3aabaaaaa cap_3aabaaaab

private theorem cap_3aabaaab : Cert.bounded ad 66 11 [16,24,27,18,13,21,58,14,20,70,5,26,23,39,19,29,45,59,62,11,63,65,54,69,57,60,22] = true := by decide +kernel

private theorem cap_3aabaaa : Cert.bounded ad 67 12 [17,16,24,27,18,13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] = true := 
  combine 17 [16,24,27,18,13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] 66 11 cap_3aabaaaa cap_3aabaaab

private theorem cap_3aabaaba : Cert.bounded ad 66 11 [16,24,27,18,13,31,58,14,70,67,5,26,40,23,10,39,19,29,32,64,59,62,11,66,36,65,25,69,57,60,22] = true := by decide +kernel

private theorem cap_3aabaabb : Cert.bounded ad 66 10 [16,24,27,18,13,58,14,70,5,26,23,39,19,29,59,62,11,65,69,57,60,22] = true := by decide +kernel

private theorem cap_3aabaab : Cert.bounded ad 67 11 [17,16,24,27,18,13,31,58,14,70,67,5,26,40,23,10,39,19,29,32,64,59,62,11,66,36,65,25,69,57,60,22] = true := 
  combine 17 [16,24,27,18,13,31,58,14,70,67,5,26,40,23,10,39,19,29,32,64,59,62,11,66,36,65,25,69,57,60,22] 66 10 cap_3aabaaba cap_3aabaabb

private theorem cap_3aabaa : Cert.bounded ad 68 12 [12,17,16,24,27,18,13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] = true := 
  combine 12 [17,16,24,27,18,13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] 67 11 cap_3aabaaa cap_3aabaab

private theorem cap_3aabab : Cert.bounded ad 68 11 [12,17,16,24,27,13,21,31,58,14,70,67,5,26,23,10,19,29,32,64,59,11,66,36,65,54,25,69,57,22] = true := by decide +kernel

private theorem cap_3aaba : Cert.bounded ad 69 12 [8,12,17,16,24,27,18,13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] = true := 
  combine 8 [12,17,16,24,27,18,13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] 68 11 cap_3aabaa cap_3aabab

private theorem cap_3aabb : Cert.bounded ad 69 11 [8,12,17,16,24,27,13,21,31,58,14,20,67,5,40,23,39,19,29,32,45,64,11,36,65,54,25,69,57,60] = true := by decide +kernel

private theorem cap_3aab : Cert.bounded ad 70 12 [7,8,12,17,16,24,27,18,13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] = true := 
  combine 7 [8,12,17,16,24,27,18,13,21,31,58,14,20,70,67,5,26,40,23,10,39,19,29,32,45,64,59,62,11,63,66,36,65,54,25,69,57,60,22] 69 11 cap_3aaba cap_3aabb

private theorem cap_3aa : Cert.bounded ad 71 13 [6,7,8,12,17,16,24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 6 [7,8,12,17,16,24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 70 12 cap_3aaa cap_3aab

private theorem cap_3abaaaaaaaaaaaa : Cert.bounded ad 59 12 [44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] = true := by decide +kernel

private theorem cap_3abaaaaaaaaaaab : Cert.bounded ad 59 11 [44,33,14,20,5,26,48,10,19,29,32,35,11,63,37,36,50,47,25,69,51,57,22] = true := by decide +kernel

private theorem cap_3abaaaaaaaaaaa : Cert.bounded ad 60 12 [15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] = true := 
  combine 15 [44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] 59 11 cap_3abaaaaaaaaaaaa cap_3abaaaaaaaaaaab

private theorem cap_3abaaaaaaaaaab : Cert.bounded ad 60 11 [15,44,33,14,20,26,48,40,23,10,39,29,62,35,11,37,36,50,54,25,51,60,22] = true := by decide +kernel

private theorem cap_3abaaaaaaaaaa : Cert.bounded ad 61 12 [13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] = true := 
  combine 13 [15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] 60 11 cap_3abaaaaaaaaaaa cap_3abaaaaaaaaaab

private theorem cap_3abaaaaaaaaab : Cert.bounded ad 61 11 [13,15,44,14,20,5,26,40,23,10,39,19,32,62,35,11,63,37,25,51,57,60,22] = true := by decide +kernel

private theorem cap_3abaaaaaaaaa : Cert.bounded ad 62 12 [18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] = true := 
  combine 18 [13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] 61 11 cap_3abaaaaaaaaaa cap_3abaaaaaaaaab

private theorem cap_3abaaaaaaaab : Cert.bounded ad 62 11 [18,13,15,44,33,14,20,5,26,48,40,10,39,29,32,35,11,37,36,50,47,25,51,60,22] = true := by decide +kernel

private theorem cap_3abaaaaaaaa : Cert.bounded ad 63 12 [30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] = true := 
  combine 30 [18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] 62 11 cap_3abaaaaaaaaa cap_3abaaaaaaaab

private theorem cap_3abaaaaaaab : Cert.bounded ad 63 11 [30,18,13,15,44,33,14,20,5,26,23,39,19,29,32,62,35,11,37,36,50,25,51,57,60,22] = true := by decide +kernel

private theorem cap_3abaaaaaaa : Cert.bounded ad 64 12 [27,30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] = true := 
  combine 27 [30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] 63 11 cap_3abaaaaaaaa cap_3abaaaaaaab

private theorem cap_3abaaaaaab : Cert.bounded ad 64 11 [27,30,18,13,15,44,14,20,5,26,48,40,23,29,32,35,11,63,37,36,50,47,54,25,69,51,57,60,22] = true := by decide +kernel

private theorem cap_3abaaaaaa : Cert.bounded ad 65 12 [24,27,30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] = true := 
  combine 24 [27,30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] 64 11 cap_3abaaaaaaa cap_3abaaaaaab

private theorem cap_3abaaaaab : Cert.bounded ad 65 11 [24,27,18,13,15,44,33,14,20,26,48,40,23,10,19,29,62,35,11,63,37,36,50,54,25,69,51,57,22] = true := by decide +kernel

private theorem cap_3abaaaaa : Cert.bounded ad 66 12 [16,24,27,30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] = true := 
  combine 16 [24,27,30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] 65 11 cap_3abaaaaaa cap_3abaaaaab

private theorem cap_3abaaaab : Cert.bounded ad 66 11 [16,24,27,30,18,13,15,44,33,14,20,5,26,48,23,39,19,29,62,35,11,63,37,50,47,54,69,57,60,22] = true := by decide +kernel

private theorem cap_3abaaaa : Cert.bounded ad 67 12 [17,16,24,27,30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] = true := 
  combine 17 [16,24,27,30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] 66 11 cap_3abaaaaa cap_3abaaaab

private theorem cap_3abaaab : Cert.bounded ad 67 11 [17,16,24,27,30,18,13,15,14,5,26,48,40,23,10,39,19,29,32,62,35,11,37,36,25,69,57,60,22] = true := by decide +kernel

private theorem cap_3abaaa : Cert.bounded ad 68 12 [12,17,16,24,27,30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] = true := 
  combine 12 [17,16,24,27,30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] 67 11 cap_3abaaaa cap_3abaaab

private theorem cap_3abaab : Cert.bounded ad 68 11 [12,17,16,24,27,30,13,15,44,33,14,5,26,48,23,10,19,29,32,11,36,50,47,54,25,69,57,22] = true := by decide +kernel

private theorem cap_3abaa : Cert.bounded ad 69 12 [8,12,17,16,24,27,30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] = true := 
  combine 8 [12,17,16,24,27,30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] 68 11 cap_3abaaa cap_3abaab

private theorem cap_3abab : Cert.bounded ad 69 11 [8,12,17,16,24,27,30,13,15,33,14,20,5,48,40,23,39,19,29,32,35,11,36,50,47,54,25,69,51,57,60] = true := by decide +kernel

private theorem cap_3aba : Cert.bounded ad 70 12 [7,8,12,17,16,24,27,30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] = true := 
  combine 7 [8,12,17,16,24,27,30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] 69 11 cap_3abaa cap_3abab

private theorem cap_3abba : Cert.bounded ad 69 11 [8,12,17,16,24,27,18,13,14,20,5,26,40,23,10,39,19,29,32,62,11,63,36,54,25,69,57,60,22] = true := by decide +kernel

private theorem cap_3abbb : Cert.bounded ad 69 10 [8,12,17,16,24,27,13,14,20,5,40,23,39,19,29,32,11,36,54,25,69,57,60] = true := by decide +kernel

private theorem cap_3abb : Cert.bounded ad 70 11 [7,8,12,17,16,24,27,18,13,14,20,5,26,40,23,10,39,19,29,32,62,11,63,36,54,25,69,57,60,22] = true := 
  combine 7 [8,12,17,16,24,27,18,13,14,20,5,26,40,23,10,39,19,29,32,62,11,63,36,54,25,69,57,60,22] 69 10 cap_3abba cap_3abbb

private theorem cap_3ab : Cert.bounded ad 71 12 [6,7,8,12,17,16,24,27,30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] = true := 
  combine 6 [7,8,12,17,16,24,27,30,18,13,15,44,33,14,20,5,26,48,40,23,10,39,19,29,32,62,35,11,63,37,36,50,47,54,25,69,51,57,60,22] 70 11 cap_3aba cap_3abb

private theorem cap_3a : Cert.bounded ad 72 13 [9,6,7,8,12,17,16,24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] = true := 
  combine 9 [6,7,8,12,17,16,24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 71 12 cap_3aa cap_3ab

private theorem cap_3baaaaaaaaaaaaa : Cert.bounded ad 59 12 [58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] = true := by decide +kernel

private theorem cap_3baaaaaaaaaaaab : Cert.bounded ad 59 11 [58,15,44,33,14,67,5,23,10,19,32,45,59,35,11,63,55,50,65,47,54,25,51,57,22] = true := by decide +kernel

private theorem cap_3baaaaaaaaaaaa : Cert.bounded ad 60 12 [21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] = true := 
  combine 21 [58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] 59 11 cap_3baaaaaaaaaaaaa cap_3baaaaaaaaaaaab

private theorem cap_3baaaaaaaaaaab : Cert.bounded ad 60 11 [21,58,15,44,33,14,67,48,23,10,39,45,59,35,11,36,55,50,65,54,25,51,22] = true := by decide +kernel

private theorem cap_3baaaaaaaaaaa : Cert.bounded ad 61 12 [13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] = true := 
  combine 13 [21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] 60 11 cap_3baaaaaaaaaaaa cap_3baaaaaaaaaaab

private theorem cap_3baaaaaaaaaab : Cert.bounded ad 61 11 [13,21,58,15,44,14,67,5,23,10,39,19,32,45,59,35,11,63,55,65,25,51,57,22] = true := by decide +kernel

private theorem cap_3baaaaaaaaaa : Cert.bounded ad 62 12 [18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] = true := 
  combine 18 [13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] 61 11 cap_3baaaaaaaaaaa cap_3baaaaaaaaaab

private theorem cap_3baaaaaaaaab : Cert.bounded ad 62 11 [18,13,21,15,44,33,14,67,5,48,10,39,32,45,59,35,11,36,55,50,65,47,25,51,22] = true := by decide +kernel

private theorem cap_3baaaaaaaaa : Cert.bounded ad 63 12 [30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] = true := 
  combine 30 [18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] 62 11 cap_3baaaaaaaaaa cap_3baaaaaaaaab

private theorem cap_3baaaaaaaab : Cert.bounded ad 63 11 [30,18,13,21,58,15,44,33,14,5,23,39,19,32,45,59,35,11,36,55,50,65,25,51,57,22] = true := by decide +kernel

private theorem cap_3baaaaaaaa : Cert.bounded ad 64 12 [27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] = true := 
  combine 27 [30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] 63 11 cap_3baaaaaaaaa cap_3baaaaaaaab

private theorem cap_3baaaaaaab : Cert.bounded ad 64 11 [27,30,18,13,21,15,44,14,5,48,23,32,35,11,63,36,50,65,47,54,25,69,51,57,22] = true := by decide +kernel

private theorem cap_3baaaaaaa : Cert.bounded ad 65 12 [24,27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] = true := 
  combine 24 [27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] 64 11 cap_3baaaaaaaa cap_3baaaaaaab

private theorem cap_3baaaaaab : Cert.bounded ad 65 11 [24,27,18,13,21,58,15,44,33,14,48,23,10,19,35,11,63,36,50,54,25,69,51,57,22] = true := by decide +kernel

private theorem cap_3baaaaaa : Cert.bounded ad 66 12 [16,24,27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] = true := 
  combine 16 [24,27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] 65 11 cap_3baaaaaaa cap_3baaaaaab

private theorem cap_3baaaaab : Cert.bounded ad 66 11 [16,24,27,30,18,13,21,58,15,44,33,14,5,48,23,39,19,45,59,35,11,63,55,50,65,47,54,69,57,22] = true := by decide +kernel

private theorem cap_3baaaaa : Cert.bounded ad 67 12 [17,16,24,27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] = true := 
  combine 17 [16,24,27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] 66 11 cap_3baaaaaa cap_3baaaaab

private theorem cap_3baaaab : Cert.bounded ad 67 11 [17,16,24,27,30,18,13,58,15,14,67,5,48,23,10,39,19,32,59,35,11,36,55,65,25,69,57,22] = true := by decide +kernel

private theorem cap_3baaaa : Cert.bounded ad 68 12 [12,17,16,24,27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] = true := 
  combine 12 [17,16,24,27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] 67 11 cap_3baaaaa cap_3baaaab

private theorem cap_3baaab : Cert.bounded ad 68 11 [12,17,16,24,27,30,13,21,58,15,44,33,14,67,5,48,23,10,19,32,59,11,36,55,50,65,47,54,25,69,57,22] = true := by decide +kernel

private theorem cap_3baaa : Cert.bounded ad 69 12 [8,12,17,16,24,27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] = true := 
  combine 8 [12,17,16,24,27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] 68 11 cap_3baaaa cap_3baaab

private theorem cap_3baaba : Cert.bounded ad 68 11 [12,17,16,24,27,30,13,21,58,15,33,14,67,5,48,23,39,19,32,45,35,11,36,55,50,65,47,54,25,69,51,57] = true := by decide +kernel

private theorem cap_3baabb : Cert.bounded ad 68 10 [12,17,16,24,27,30,13,21,58,15,33,14,67,5,48,23,19,32,11,36,55,50,65,47,54,25,69,57] = true := by decide +kernel

private theorem cap_3baab : Cert.bounded ad 69 11 [8,12,17,16,24,27,30,13,21,58,15,33,14,67,5,48,23,39,19,32,45,35,11,36,55,50,65,47,54,25,69,51,57] = true := 
  combine 8 [12,17,16,24,27,30,13,21,58,15,33,14,67,5,48,23,39,19,32,45,35,11,36,55,50,65,47,54,25,69,51,57] 68 10 cap_3baaba cap_3baabb

private theorem cap_3baa : Cert.bounded ad 70 12 [7,8,12,17,16,24,27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] = true := 
  combine 7 [8,12,17,16,24,27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] 69 11 cap_3baaa cap_3baab

private theorem cap_3bab : Cert.bounded ad 70 11 [7,8,12,17,16,24,27,18,13,21,58,14,67,5,23,10,39,19,32,45,59,11,63,36,65,54,25,69,57,22] = true := by decide +kernel

private theorem cap_3ba : Cert.bounded ad 71 12 [6,7,8,12,17,16,24,27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] = true := 
  combine 6 [7,8,12,17,16,24,27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] 70 11 cap_3baa cap_3bab

private theorem cap_3bbaa : Cert.bounded ad 69 11 [8,12,17,16,24,27,30,18,13,15,44,33,14,5,48,23,10,39,19,32,35,11,63,36,50,47,54,25,69,51,57,22] = true := by decide +kernel

private theorem cap_3bbab : Cert.bounded ad 69 10 [8,12,17,16,24,27,30,13,15,33,14,5,48,23,39,19,32,35,11,36,50,47,54,25,69,51,57] = true := by decide +kernel

private theorem cap_3bba : Cert.bounded ad 70 11 [7,8,12,17,16,24,27,30,18,13,15,44,33,14,5,48,23,10,39,19,32,35,11,63,36,50,47,54,25,69,51,57,22] = true := 
  combine 7 [8,12,17,16,24,27,30,18,13,15,44,33,14,5,48,23,10,39,19,32,35,11,63,36,50,47,54,25,69,51,57,22] 69 10 cap_3bbaa cap_3bbab

private theorem cap_3bbb : Cert.bounded ad 70 10 [7,8,12,17,16,24,27,18,13,14,5,23,10,39,19,32,11,63,36,54,25,69,57,22] = true := by decide +kernel

private theorem cap_3bb : Cert.bounded ad 71 11 [6,7,8,12,17,16,24,27,30,18,13,15,44,33,14,5,48,23,10,39,19,32,35,11,63,36,50,47,54,25,69,51,57,22] = true := 
  combine 6 [7,8,12,17,16,24,27,30,18,13,15,44,33,14,5,48,23,10,39,19,32,35,11,63,36,50,47,54,25,69,51,57,22] 70 10 cap_3bba cap_3bbb

private theorem cap_3b : Cert.bounded ad 72 12 [9,6,7,8,12,17,16,24,27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] = true := 
  combine 9 [6,7,8,12,17,16,24,27,30,18,13,21,58,15,44,33,14,67,5,48,23,10,39,19,32,45,59,35,11,63,36,55,50,65,47,54,25,69,51,57,22] 71 11 cap_3ba cap_3bb

theorem cap_3 : Cert.bounded ad 73 13 (adTail 3) = true := 
  combine 4 [9,6,7,8,12,17,16,24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22] 72 12 cap_3a cap_3b

end E151Witness73
#print axioms E151Witness73.cap_3
