import Witness73Base
namespace E151Witness73
open E151Witness46
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

private theorem cap_0aaaaaaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 47 13 [19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 47 12 [19,67,71,21,63,61,15,49,16,46,48,28,26,10,31,18,44,1,40,34,20,33,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 48 13 [2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 2 [19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 47 12 cap_0aaaaaaaaaaaaaaaaaaaaaaaaaa cap_0aaaaaaaaaaaaaaaaaaaaaaaaab

private theorem cap_0aaaaaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 48 12 [2,19,67,71,21,63,61,56,49,72,16,46,48,52,28,26,31,18,44,1,40,34,20,33,41,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 49 13 [42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 42 [2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 48 12 cap_0aaaaaaaaaaaaaaaaaaaaaaaaa cap_0aaaaaaaaaaaaaaaaaaaaaaaab

private theorem cap_0aaaaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 49 12 [42,2,19,67,21,63,61,15,56,49,72,25,16,46,48,52,26,31,18,44,1,40,20,33,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 50 13 [14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 14 [42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 49 12 cap_0aaaaaaaaaaaaaaaaaaaaaaaa cap_0aaaaaaaaaaaaaaaaaaaaaaab

private theorem cap_0aaaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 50 12 [14,42,2,19,67,71,61,15,56,49,72,25,16,46,48,52,28,26,31,51,1,40,34,33,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 51 13 [53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 53 [14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 50 12 cap_0aaaaaaaaaaaaaaaaaaaaaaa cap_0aaaaaaaaaaaaaaaaaaaaaab

private theorem cap_0aaaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 51 12 [53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,52,28,26,10,31,18,32,51,1,40,20,41,43] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 52 13 [64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 64 [53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 51 12 cap_0aaaaaaaaaaaaaaaaaaaaaa cap_0aaaaaaaaaaaaaaaaaaaaab

private theorem cap_0aaaaaaaaaaaaaaaaaaaab : Cert.bounded ad 52 12 [64,53,14,42,2,19,67,71,21,61,15,56,72,25,16,46,48,52,28,26,10,31,32,44,1,34,33,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaaaaaaa : Cert.bounded ad 53 13 [8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 8 [64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 52 12 cap_0aaaaaaaaaaaaaaaaaaaaa cap_0aaaaaaaaaaaaaaaaaaaab

private theorem cap_0aaaaaaaaaaaaaaaaaaaba : Cert.bounded ad 52 12 [64,53,14,42,71,21,63,61,15,56,49,72,25,16,48,52,28,26,31,18,32,44,51,40,34,20,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaaaaaabb : Cert.bounded ad 52 11 [64,53,14,42,71,21,61,15,56,72,25,16,48,52,28,26,31,32,44,34,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaaaaaab : Cert.bounded ad 53 12 [8,64,53,14,42,71,21,63,61,15,56,49,72,25,16,48,52,28,26,31,18,32,44,51,40,34,20,41,43,30,9] = true := 
  combine 8 [64,53,14,42,71,21,63,61,15,56,49,72,25,16,48,52,28,26,31,18,32,44,51,40,34,20,41,43,30,9] 52 11 cap_0aaaaaaaaaaaaaaaaaaaba cap_0aaaaaaaaaaaaaaaaaaabb

private theorem cap_0aaaaaaaaaaaaaaaaaaa : Cert.bounded ad 54 13 [24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 24 [8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 53 12 cap_0aaaaaaaaaaaaaaaaaaaa cap_0aaaaaaaaaaaaaaaaaaab

private theorem cap_0aaaaaaaaaaaaaaaaaab : Cert.bounded ad 54 12 [24,8,64,53,14,42,2,19,67,71,21,63,56,72,25,16,46,52,28,26,10,31,18,32,1,40,34,20,41,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaaaaa : Cert.bounded ad 55 13 [6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 6 [24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 54 12 cap_0aaaaaaaaaaaaaaaaaaa cap_0aaaaaaaaaaaaaaaaaab

private theorem cap_0aaaaaaaaaaaaaaaaaba : Cert.bounded ad 54 12 [24,8,64,53,14,42,2,19,67,71,21,61,15,56,49,25,16,48,52,28,31,32,51,1,40,34,20,33,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaaaabb : Cert.bounded ad 54 11 [24,8,64,53,14,42,2,19,67,71,21,56,25,16,52,28,31,32,1,40,34,20,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaaaab : Cert.bounded ad 55 12 [6,24,8,64,53,14,42,2,19,67,71,21,61,15,56,49,25,16,48,52,28,31,32,51,1,40,34,20,33,43,30,9] = true := 
  combine 6 [24,8,64,53,14,42,2,19,67,71,21,61,15,56,49,25,16,48,52,28,31,32,51,1,40,34,20,33,43,30,9] 54 11 cap_0aaaaaaaaaaaaaaaaaba cap_0aaaaaaaaaaaaaaaaabb

private theorem cap_0aaaaaaaaaaaaaaaaa : Cert.bounded ad 56 13 [7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 7 [6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 55 12 cap_0aaaaaaaaaaaaaaaaaa cap_0aaaaaaaaaaaaaaaaab

private theorem cap_0aaaaaaaaaaaaaaaaba : Cert.bounded ad 55 12 [6,24,8,64,14,42,2,19,67,71,21,63,61,25,16,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaaabb : Cert.bounded ad 55 11 [6,24,8,64,14,42,2,19,67,71,21,61,25,16,48,52,28,31,32,51,1,40,34,20,33,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaaab : Cert.bounded ad 56 12 [7,6,24,8,64,14,42,2,19,67,71,21,63,61,25,16,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,9] = true := 
  combine 7 [6,24,8,64,14,42,2,19,67,71,21,63,61,25,16,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,9] 55 11 cap_0aaaaaaaaaaaaaaaaba cap_0aaaaaaaaaaaaaaaabb

private theorem cap_0aaaaaaaaaaaaaaaa : Cert.bounded ad 57 13 [23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 23 [7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 56 12 cap_0aaaaaaaaaaaaaaaaa cap_0aaaaaaaaaaaaaaaab

private theorem cap_0aaaaaaaaaaaaaaaba : Cert.bounded ad 56 12 [7,6,24,8,53,14,42,2,19,67,71,21,63,15,49,72,25,16,46,48,52,28,10,18,32,44,51,1,34,33,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaabb : Cert.bounded ad 56 11 [7,6,24,8,14,42,2,19,67,71,21,63,25,16,48,52,28,10,18,32,44,51,1,34,33,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaab : Cert.bounded ad 57 12 [23,7,6,24,8,53,14,42,2,19,67,71,21,63,15,49,72,25,16,46,48,52,28,10,18,32,44,51,1,34,33,43,30,9] = true := 
  combine 23 [7,6,24,8,53,14,42,2,19,67,71,21,63,15,49,72,25,16,46,48,52,28,10,18,32,44,51,1,34,33,43,30,9] 56 11 cap_0aaaaaaaaaaaaaaaba cap_0aaaaaaaaaaaaaaabb

private theorem cap_0aaaaaaaaaaaaaaa : Cert.bounded ad 58 13 [4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 4 [23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 57 12 cap_0aaaaaaaaaaaaaaaa cap_0aaaaaaaaaaaaaaab

private theorem cap_0aaaaaaaaaaaaaabaaaa : Cert.bounded ad 54 12 [24,8,64,53,19,67,71,61,15,56,72,25,16,46,48,52,28,26,10,31,32,51,1,40,34,33,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaabaaab : Cert.bounded ad 54 11 [24,8,64,53,19,67,71,56,72,25,16,46,52,28,26,10,31,32,1,40,34,41,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaabaaa : Cert.bounded ad 55 12 [6,24,8,64,53,19,67,71,61,15,56,72,25,16,46,48,52,28,26,10,31,32,51,1,40,34,33,41,43,30,9] = true := 
  combine 6 [24,8,64,53,19,67,71,61,15,56,72,25,16,46,48,52,28,26,10,31,32,51,1,40,34,33,41,43,30,9] 54 11 cap_0aaaaaaaaaaaaaabaaaa cap_0aaaaaaaaaaaaaabaaab

private theorem cap_0aaaaaaaaaaaaaabaab : Cert.bounded ad 55 11 [6,24,8,64,53,19,67,71,61,15,56,25,16,48,52,28,31,32,51,1,40,34,33,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaabaa : Cert.bounded ad 56 12 [7,6,24,8,64,53,19,67,71,61,15,56,72,25,16,46,48,52,28,26,10,31,32,51,1,40,34,33,41,43,30,9] = true := 
  combine 7 [6,24,8,64,53,19,67,71,61,15,56,72,25,16,46,48,52,28,26,10,31,32,51,1,40,34,33,41,43,30,9] 55 11 cap_0aaaaaaaaaaaaaabaaa cap_0aaaaaaaaaaaaaabaab

private theorem cap_0aaaaaaaaaaaaaabab : Cert.bounded ad 56 11 [7,6,24,8,64,19,67,71,61,25,16,48,52,28,26,10,31,32,51,1,40,34,33,41,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaaba : Cert.bounded ad 57 12 [23,7,6,24,8,64,53,19,67,71,61,15,56,72,25,16,46,48,52,28,26,10,31,32,51,1,40,34,33,41,43,30,9] = true := 
  combine 23 [7,6,24,8,64,53,19,67,71,61,15,56,72,25,16,46,48,52,28,26,10,31,32,51,1,40,34,33,41,43,30,9] 56 11 cap_0aaaaaaaaaaaaaabaa cap_0aaaaaaaaaaaaaabab

private theorem cap_0aaaaaaaaaaaaaabb : Cert.bounded ad 57 11 [23,7,6,24,8,53,19,67,71,15,72,25,16,46,48,52,28,10,32,51,1,34,33,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaab : Cert.bounded ad 58 12 [4,23,7,6,24,8,64,53,19,67,71,61,15,56,72,25,16,46,48,52,28,26,10,31,32,51,1,40,34,33,41,43,30,9] = true := 
  combine 4 [23,7,6,24,8,64,53,19,67,71,61,15,56,72,25,16,46,48,52,28,26,10,31,32,51,1,40,34,33,41,43,30,9] 57 11 cap_0aaaaaaaaaaaaaaba cap_0aaaaaaaaaaaaaabb

private theorem cap_0aaaaaaaaaaaaaa : Cert.bounded ad 59 13 [36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 36 [4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 58 12 cap_0aaaaaaaaaaaaaaa cap_0aaaaaaaaaaaaaab

private theorem cap_0aaaaaaaaaaaaabaaa : Cert.bounded ad 56 12 [7,6,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,10,31,18,44,51,1,34,33] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaabaab : Cert.bounded ad 56 11 [7,6,8,64,14,42,2,19,67,71,21,63,61,25,16,48,52,28,10,31,18,44,51,1,34,33] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaabaa : Cert.bounded ad 57 12 [23,7,6,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,10,31,18,44,51,1,34,33] = true := 
  combine 23 [7,6,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,10,31,18,44,51,1,34,33] 56 11 cap_0aaaaaaaaaaaaabaaa cap_0aaaaaaaaaaaaabaab

private theorem cap_0aaaaaaaaaaaaabab : Cert.bounded ad 57 11 [23,7,6,8,53,14,42,2,19,67,71,21,63,15,49,72,25,16,46,48,52,28,10,18,44,51,1,34,33] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaaba : Cert.bounded ad 58 12 [4,23,7,6,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,10,31,18,44,51,1,34,33] = true := 
  combine 4 [23,7,6,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,10,31,18,44,51,1,34,33] 57 11 cap_0aaaaaaaaaaaaabaa cap_0aaaaaaaaaaaaabab

private theorem cap_0aaaaaaaaaaaaabb : Cert.bounded ad 58 11 [4,23,7,6,8,64,53,19,67,71,61,15,56,72,25,16,46,48,52,28,10,31,51,1,34,33] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaab : Cert.bounded ad 59 12 [36,4,23,7,6,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,10,31,18,44,51,1,34,33] = true := 
  combine 36 [4,23,7,6,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,10,31,18,44,51,1,34,33] 58 11 cap_0aaaaaaaaaaaaaba cap_0aaaaaaaaaaaaabb

private theorem cap_0aaaaaaaaaaaaa : Cert.bounded ad 60 13 [58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 58 [36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 59 12 cap_0aaaaaaaaaaaaaa cap_0aaaaaaaaaaaaab

private theorem cap_0aaaaaaaaaaaabaaaaa : Cert.bounded ad 55 12 [6,24,8,64,53,14,42,2,19,67,15,49,72,25,16,46,48,52,28,26,10,31,18,32,1,40,34,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaabaaaab : Cert.bounded ad 55 11 [6,24,8,64,53,14,42,2,19,67,15,49,25,16,48,52,28,31,32,1,40,34,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaabaaaa : Cert.bounded ad 56 12 [7,6,24,8,64,53,14,42,2,19,67,15,49,72,25,16,46,48,52,28,26,10,31,18,32,1,40,34,41,43,30,9] = true := 
  combine 7 [6,24,8,64,53,14,42,2,19,67,15,49,72,25,16,46,48,52,28,26,10,31,18,32,1,40,34,41,43,30,9] 55 11 cap_0aaaaaaaaaaaabaaaaa cap_0aaaaaaaaaaaabaaaab

private theorem cap_0aaaaaaaaaaaabaaab : Cert.bounded ad 56 11 [7,6,24,8,64,14,42,2,19,67,25,16,48,52,28,26,10,31,18,32,1,40,34,41,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaabaaa : Cert.bounded ad 57 12 [23,7,6,24,8,64,53,14,42,2,19,67,15,49,72,25,16,46,48,52,28,26,10,31,18,32,1,40,34,41,43,30,9] = true := 
  combine 23 [7,6,24,8,64,53,14,42,2,19,67,15,49,72,25,16,46,48,52,28,26,10,31,18,32,1,40,34,41,43,30,9] 56 11 cap_0aaaaaaaaaaaabaaaa cap_0aaaaaaaaaaaabaaab

private theorem cap_0aaaaaaaaaaaabaab : Cert.bounded ad 57 11 [23,7,6,24,8,53,14,42,2,19,67,15,49,72,25,16,46,48,52,28,10,18,32,1,34,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaabaa : Cert.bounded ad 58 12 [4,23,7,6,24,8,64,53,14,42,2,19,67,15,49,72,25,16,46,48,52,28,26,10,31,18,32,1,40,34,41,43,30,9] = true := 
  combine 4 [23,7,6,24,8,64,53,14,42,2,19,67,15,49,72,25,16,46,48,52,28,26,10,31,18,32,1,40,34,41,43,30,9] 57 11 cap_0aaaaaaaaaaaabaaa cap_0aaaaaaaaaaaabaab

private theorem cap_0aaaaaaaaaaaabab : Cert.bounded ad 58 11 [4,23,7,6,24,8,64,53,19,67,15,72,25,16,46,48,52,28,26,10,31,32,1,40,34,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaaba : Cert.bounded ad 59 12 [36,4,23,7,6,24,8,64,53,14,42,2,19,67,15,49,72,25,16,46,48,52,28,26,10,31,18,32,1,40,34,41,43,30,9] = true := 
  combine 36 [4,23,7,6,24,8,64,53,14,42,2,19,67,15,49,72,25,16,46,48,52,28,26,10,31,18,32,1,40,34,41,43,30,9] 58 11 cap_0aaaaaaaaaaaabaa cap_0aaaaaaaaaaaabab

private theorem cap_0aaaaaaaaaaaabb : Cert.bounded ad 59 11 [36,4,23,7,6,8,64,53,14,42,2,19,67,15,49,72,25,16,46,48,52,28,10,31,18,1,34] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaab : Cert.bounded ad 60 12 [58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,15,49,72,25,16,46,48,52,28,26,10,31,18,32,1,40,34,41,43,30,9] = true := 
  combine 58 [36,4,23,7,6,24,8,64,53,14,42,2,19,67,15,49,72,25,16,46,48,52,28,26,10,31,18,32,1,40,34,41,43,30,9] 59 11 cap_0aaaaaaaaaaaaba cap_0aaaaaaaaaaaabb

private theorem cap_0aaaaaaaaaaaa : Cert.bounded ad 61 13 [12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 12 [58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 60 12 cap_0aaaaaaaaaaaaa cap_0aaaaaaaaaaaab

private theorem cap_0aaaaaaaaaaabaaaaaa : Cert.bounded ad 55 12 [24,64,53,42,2,19,67,71,21,63,15,56,49,72,16,46,52,28,10,31,18,32,51,1,40,34,20,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaabaaaaab : Cert.bounded ad 55 11 [24,64,53,42,2,19,67,71,21,63,56,72,16,46,52,28,10,31,18,32,1,40,34,20,41,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaabaaaaa : Cert.bounded ad 56 12 [6,24,64,53,42,2,19,67,71,21,63,15,56,49,72,16,46,52,28,10,31,18,32,51,1,40,34,20,41,43,30,9] = true := 
  combine 6 [24,64,53,42,2,19,67,71,21,63,15,56,49,72,16,46,52,28,10,31,18,32,51,1,40,34,20,41,43,30,9] 55 11 cap_0aaaaaaaaaaabaaaaaa cap_0aaaaaaaaaaabaaaaab

private theorem cap_0aaaaaaaaaaabaaaab : Cert.bounded ad 56 11 [6,24,64,53,42,2,19,67,71,21,15,56,49,16,52,28,31,32,51,1,40,34,20,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaabaaaa : Cert.bounded ad 57 12 [7,6,24,64,53,42,2,19,67,71,21,63,15,56,49,72,16,46,52,28,10,31,18,32,51,1,40,34,20,41,43,30,9] = true := 
  combine 7 [6,24,64,53,42,2,19,67,71,21,63,15,56,49,72,16,46,52,28,10,31,18,32,51,1,40,34,20,41,43,30,9] 56 11 cap_0aaaaaaaaaaabaaaaa cap_0aaaaaaaaaaabaaaab

private theorem cap_0aaaaaaaaaaabaaab : Cert.bounded ad 57 11 [7,6,24,53,42,2,19,67,71,21,63,15,49,72,16,46,52,28,10,18,32,51,1,34,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaabaaa : Cert.bounded ad 58 12 [4,7,6,24,64,53,42,2,19,67,71,21,63,15,56,49,72,16,46,52,28,10,31,18,32,51,1,40,34,20,41,43,30,9] = true := 
  combine 4 [7,6,24,64,53,42,2,19,67,71,21,63,15,56,49,72,16,46,52,28,10,31,18,32,51,1,40,34,20,41,43,30,9] 57 11 cap_0aaaaaaaaaaabaaaa cap_0aaaaaaaaaaabaaab

private theorem cap_0aaaaaaaaaaabaab : Cert.bounded ad 58 11 [4,7,6,24,64,53,19,67,71,15,56,72,16,46,52,28,10,31,32,51,1,40,34,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaabaa : Cert.bounded ad 59 12 [36,4,7,6,24,64,53,42,2,19,67,71,21,63,15,56,49,72,16,46,52,28,10,31,18,32,51,1,40,34,20,41,43,30,9] = true := 
  combine 36 [4,7,6,24,64,53,42,2,19,67,71,21,63,15,56,49,72,16,46,52,28,10,31,18,32,51,1,40,34,20,41,43,30,9] 58 11 cap_0aaaaaaaaaaabaaa cap_0aaaaaaaaaaabaab

private theorem cap_0aaaaaaaaaaabab : Cert.bounded ad 59 11 [36,4,7,6,64,53,42,2,19,67,71,21,63,15,56,49,72,16,46,52,28,10,31,18,51,1,34] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaaba : Cert.bounded ad 60 12 [58,36,4,7,6,24,64,53,42,2,19,67,71,21,63,15,56,49,72,16,46,52,28,10,31,18,32,51,1,40,34,20,41,43,30,9] = true := 
  combine 58 [36,4,7,6,24,64,53,42,2,19,67,71,21,63,15,56,49,72,16,46,52,28,10,31,18,32,51,1,40,34,20,41,43,30,9] 59 11 cap_0aaaaaaaaaaabaa cap_0aaaaaaaaaaabab

private theorem cap_0aaaaaaaaaaabb : Cert.bounded ad 60 11 [58,36,4,7,6,24,64,53,42,2,19,67,15,49,72,16,46,52,28,10,31,18,32,1,40,34,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaab : Cert.bounded ad 61 12 [12,58,36,4,7,6,24,64,53,42,2,19,67,71,21,63,15,56,49,72,16,46,52,28,10,31,18,32,51,1,40,34,20,41,43,30,9] = true := 
  combine 12 [58,36,4,7,6,24,64,53,42,2,19,67,71,21,63,15,56,49,72,16,46,52,28,10,31,18,32,51,1,40,34,20,41,43,30,9] 60 11 cap_0aaaaaaaaaaaba cap_0aaaaaaaaaaabb

private theorem cap_0aaaaaaaaaaa : Cert.bounded ad 62 13 [38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 38 [12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 61 12 cap_0aaaaaaaaaaaa cap_0aaaaaaaaaaab

private theorem cap_0aaaaaaaaaabaaaaa : Cert.bounded ad 57 12 [6,24,8,64,14,42,2,19,67,71,21,63,61,15,49,48,28,26,10,31,18,32,44,1,40,34,20,33,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaabaaaab : Cert.bounded ad 57 11 [6,24,8,64,14,42,2,19,67,71,21,61,15,49,48,28,31,32,1,40,34,20,33,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaabaaaa : Cert.bounded ad 58 12 [7,6,24,8,64,14,42,2,19,67,71,21,63,61,15,49,48,28,26,10,31,18,32,44,1,40,34,20,33,41,43,30,9] = true := 
  combine 7 [6,24,8,64,14,42,2,19,67,71,21,63,61,15,49,48,28,26,10,31,18,32,44,1,40,34,20,33,41,43,30,9] 57 11 cap_0aaaaaaaaaabaaaaa cap_0aaaaaaaaaabaaaab

private theorem cap_0aaaaaaaaaabaaab : Cert.bounded ad 58 11 [7,6,24,8,64,14,42,2,19,67,71,21,63,61,48,28,26,10,31,18,32,44,1,40,34,20,33,41,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaabaaa : Cert.bounded ad 59 12 [23,7,6,24,8,64,14,42,2,19,67,71,21,63,61,15,49,48,28,26,10,31,18,32,44,1,40,34,20,33,41,43,30,9] = true := 
  combine 23 [7,6,24,8,64,14,42,2,19,67,71,21,63,61,15,49,48,28,26,10,31,18,32,44,1,40,34,20,33,41,43,30,9] 58 11 cap_0aaaaaaaaaabaaaa cap_0aaaaaaaaaabaaab

private theorem cap_0aaaaaaaaaabaab : Cert.bounded ad 59 11 [23,7,6,24,8,14,42,2,19,67,71,21,63,15,49,48,28,10,18,32,44,1,34,33,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaabaa : Cert.bounded ad 60 12 [4,23,7,6,24,8,64,14,42,2,19,67,71,21,63,61,15,49,48,28,26,10,31,18,32,44,1,40,34,20,33,41,43,30,9] = true := 
  combine 4 [23,7,6,24,8,64,14,42,2,19,67,71,21,63,61,15,49,48,28,26,10,31,18,32,44,1,40,34,20,33,41,43,30,9] 59 11 cap_0aaaaaaaaaabaaa cap_0aaaaaaaaaabaab

private theorem cap_0aaaaaaaaaabab : Cert.bounded ad 60 11 [4,23,7,6,24,8,64,14,42,2,19,67,15,49,48,28,26,10,31,18,32,1,40,34,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaaba : Cert.bounded ad 61 12 [12,4,23,7,6,24,8,64,14,42,2,19,67,71,21,63,61,15,49,48,28,26,10,31,18,32,44,1,40,34,20,33,41,43,30,9] = true := 
  combine 12 [4,23,7,6,24,8,64,14,42,2,19,67,71,21,63,61,15,49,48,28,26,10,31,18,32,44,1,40,34,20,33,41,43,30,9] 60 11 cap_0aaaaaaaaaabaa cap_0aaaaaaaaaabab

private theorem cap_0aaaaaaaaaabb : Cert.bounded ad 61 11 [12,4,7,6,24,64,42,2,19,67,71,21,63,15,49,28,10,31,18,32,1,40,34,20,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaaab : Cert.bounded ad 62 12 [38,12,4,23,7,6,24,8,64,14,42,2,19,67,71,21,63,61,15,49,48,28,26,10,31,18,32,44,1,40,34,20,33,41,43,30,9] = true := 
  combine 38 [12,4,23,7,6,24,8,64,14,42,2,19,67,71,21,63,61,15,49,48,28,26,10,31,18,32,44,1,40,34,20,33,41,43,30,9] 61 11 cap_0aaaaaaaaaaba cap_0aaaaaaaaaabb

private theorem cap_0aaaaaaaaaa : Cert.bounded ad 63 13 [5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 5 [38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 62 12 cap_0aaaaaaaaaaa cap_0aaaaaaaaaab

private theorem cap_0aaaaaaaaabaaaaaaa : Cert.bounded ad 56 12 [7,6,24,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaabaaaaaab : Cert.bounded ad 56 11 [7,6,24,8,64,14,42,2,19,67,71,63,61,25,16,48,52,28,26,10,32,51,40,33,41,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaabaaaaaa : Cert.bounded ad 57 12 [23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] = true := 
  combine 23 [7,6,24,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] 56 11 cap_0aaaaaaaaabaaaaaaa cap_0aaaaaaaaabaaaaaab

private theorem cap_0aaaaaaaaabaaaaab : Cert.bounded ad 57 11 [23,7,6,24,8,53,14,42,2,19,67,71,63,15,72,25,16,46,48,52,28,10,32,51,33,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaabaaaaa : Cert.bounded ad 58 12 [4,23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] = true := 
  combine 4 [23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] 57 11 cap_0aaaaaaaaabaaaaaa cap_0aaaaaaaaabaaaaab

private theorem cap_0aaaaaaaaabaaaab : Cert.bounded ad 58 11 [4,23,7,6,24,8,64,53,19,67,71,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaabaaaa : Cert.bounded ad 59 12 [36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] = true := 
  combine 36 [4,23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] 58 11 cap_0aaaaaaaaabaaaaa cap_0aaaaaaaaabaaaab

private theorem cap_0aaaaaaaaabaaab : Cert.bounded ad 59 11 [36,4,23,7,6,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,10,51,33] = true := by decide +kernel

private theorem cap_0aaaaaaaaabaaa : Cert.bounded ad 60 12 [58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] = true := 
  combine 58 [36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] 59 11 cap_0aaaaaaaaabaaaa cap_0aaaaaaaaabaaab

private theorem cap_0aaaaaaaaabaabaa : Cert.bounded ad 58 11 [4,23,7,6,24,8,64,53,14,42,2,19,67,15,72,25,16,46,48,52,28,26,10,32,40,41,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaabaabab : Cert.bounded ad 58 10 [4,23,7,6,24,8,64,53,19,67,15,72,25,16,46,48,52,28,26,10,32,40,41,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaabaaba : Cert.bounded ad 59 11 [36,4,23,7,6,24,8,64,53,14,42,2,19,67,15,72,25,16,46,48,52,28,26,10,32,40,41,43,9] = true := 
  combine 36 [4,23,7,6,24,8,64,53,14,42,2,19,67,15,72,25,16,46,48,52,28,26,10,32,40,41,43,9] 58 10 cap_0aaaaaaaaabaabaa cap_0aaaaaaaaabaabab

private theorem cap_0aaaaaaaaabaabb : Cert.bounded ad 59 10 [36,4,23,7,6,8,64,53,14,42,2,19,67,15,72,25,16,46,48,52,28,10] = true := by decide +kernel

private theorem cap_0aaaaaaaaabaab : Cert.bounded ad 60 11 [58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,15,72,25,16,46,48,52,28,26,10,32,40,41,43,9] = true := 
  combine 58 [36,4,23,7,6,24,8,64,53,14,42,2,19,67,15,72,25,16,46,48,52,28,26,10,32,40,41,43,9] 59 10 cap_0aaaaaaaaabaaba cap_0aaaaaaaaabaabb

private theorem cap_0aaaaaaaaabaa : Cert.bounded ad 61 12 [12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] = true := 
  combine 12 [58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] 60 11 cap_0aaaaaaaaabaaa cap_0aaaaaaaaabaab

private theorem cap_0aaaaaaaaababa : Cert.bounded ad 60 11 [58,36,4,7,6,24,64,53,42,2,19,67,71,63,15,72,16,46,52,28,10,32,51,40,41,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaababb : Cert.bounded ad 60 10 [58,36,4,7,6,24,64,53,42,2,19,67,15,72,16,46,52,28,10,32,40,41,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaabab : Cert.bounded ad 61 11 [12,58,36,4,7,6,24,64,53,42,2,19,67,71,63,15,72,16,46,52,28,10,32,51,40,41,43,9] = true := 
  combine 12 [58,36,4,7,6,24,64,53,42,2,19,67,71,63,15,72,16,46,52,28,10,32,51,40,41,43,9] 60 10 cap_0aaaaaaaaababa cap_0aaaaaaaaababb

private theorem cap_0aaaaaaaaaba : Cert.bounded ad 62 12 [38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] = true := 
  combine 38 [12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] 61 11 cap_0aaaaaaaaabaa cap_0aaaaaaaaabab

private theorem cap_0aaaaaaaaabb : Cert.bounded ad 62 11 [38,12,4,23,7,6,24,8,64,14,42,2,19,67,71,63,61,15,48,28,26,10,32,40,33,41,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaab : Cert.bounded ad 63 12 [5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] = true := 
  combine 5 [38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,33,41,43,9] 62 11 cap_0aaaaaaaaaba cap_0aaaaaaaaabb

private theorem cap_0aaaaaaaaa : Cert.bounded ad 64 13 [69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 69 [5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 63 12 cap_0aaaaaaaaaa cap_0aaaaaaaaab

private theorem cap_0aaaaaaaabaaaaaa : Cert.bounded ad 58 12 [4,7,6,24,8,64,53,14,2,19,67,21,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaabaaaaab : Cert.bounded ad 58 11 [4,7,6,24,8,64,53,19,67,15,56,72,25,16,46,26,10,31,32,51,1,40,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaabaaaaa : Cert.bounded ad 59 12 [36,4,7,6,24,8,64,53,14,2,19,67,21,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] = true := 
  combine 36 [4,7,6,24,8,64,53,14,2,19,67,21,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] 58 11 cap_0aaaaaaaabaaaaaa cap_0aaaaaaaabaaaaab

private theorem cap_0aaaaaaaabaaaab : Cert.bounded ad 59 11 [36,4,7,6,8,64,53,14,2,19,67,21,63,15,56,49,72,25,16,46,10,31,18,51,1] = true := by decide +kernel

private theorem cap_0aaaaaaaabaaaa : Cert.bounded ad 60 12 [58,36,4,7,6,24,8,64,53,14,2,19,67,21,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] = true := 
  combine 58 [36,4,7,6,24,8,64,53,14,2,19,67,21,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] 59 11 cap_0aaaaaaaabaaaaa cap_0aaaaaaaabaaaab

private theorem cap_0aaaaaaaabaaab : Cert.bounded ad 60 11 [58,36,4,7,6,24,8,64,53,14,2,19,67,15,49,72,25,16,46,26,10,31,18,32,1,40,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaabaaa : Cert.bounded ad 61 12 [12,58,36,4,7,6,24,8,64,53,14,2,19,67,21,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] = true := 
  combine 12 [58,36,4,7,6,24,8,64,53,14,2,19,67,21,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] 60 11 cap_0aaaaaaaabaaaa cap_0aaaaaaaabaaab

private theorem cap_0aaaaaaaabaab : Cert.bounded ad 61 11 [12,58,36,4,7,6,24,64,53,2,19,67,21,63,15,56,49,72,16,46,10,31,18,32,51,1,40,20,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaabaa : Cert.bounded ad 62 12 [38,12,58,36,4,7,6,24,8,64,53,14,2,19,67,21,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] = true := 
  combine 38 [12,58,36,4,7,6,24,8,64,53,14,2,19,67,21,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] 61 11 cap_0aaaaaaaabaaa cap_0aaaaaaaabaab

private theorem cap_0aaaaaaaabab : Cert.bounded ad 62 11 [38,12,4,7,6,24,8,64,14,2,19,67,21,63,15,49,26,10,31,18,32,1,40,20,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaaaba : Cert.bounded ad 63 12 [5,38,12,58,36,4,7,6,24,8,64,53,14,2,19,67,21,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] = true := 
  combine 5 [38,12,58,36,4,7,6,24,8,64,53,14,2,19,67,21,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] 62 11 cap_0aaaaaaaabaa cap_0aaaaaaaabab

private theorem cap_0aaaaaaaabba : Cert.bounded ad 62 11 [38,12,58,36,4,7,6,24,8,64,53,14,2,19,67,63,15,72,25,16,46,26,10,32,51,40,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaaabbb : Cert.bounded ad 62 10 [38,12,4,7,6,24,8,64,14,2,19,67,63,15,26,10,32,40,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaaabb : Cert.bounded ad 63 11 [5,38,12,58,36,4,7,6,24,8,64,53,14,2,19,67,63,15,72,25,16,46,26,10,32,51,40,43,9] = true := 
  combine 5 [38,12,58,36,4,7,6,24,8,64,53,14,2,19,67,63,15,72,25,16,46,26,10,32,51,40,43,9] 62 10 cap_0aaaaaaaabba cap_0aaaaaaaabbb

private theorem cap_0aaaaaaaab : Cert.bounded ad 64 12 [69,5,38,12,58,36,4,7,6,24,8,64,53,14,2,19,67,21,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] = true := 
  combine 69 [5,38,12,58,36,4,7,6,24,8,64,53,14,2,19,67,21,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] 63 11 cap_0aaaaaaaaba cap_0aaaaaaaabb

private theorem cap_0aaaaaaaa : Cert.bounded ad 65 13 [11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 11 [69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 64 12 cap_0aaaaaaaaa cap_0aaaaaaaab

private theorem cap_0aaaaaaabaaaaaaaa : Cert.bounded ad 57 12 [8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaabaaaaaaab : Cert.bounded ad 57 11 [8,64,53,14,71,21,63,61,15,56,49,72,25,48,28,26,32,44,51,40,20,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaabaaaaaaa : Cert.bounded ad 58 12 [24,8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] = true := 
  combine 24 [8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] 57 11 cap_0aaaaaaabaaaaaaaa cap_0aaaaaaabaaaaaaab

private theorem cap_0aaaaaaabaaaaaab : Cert.bounded ad 58 11 [24,8,64,53,14,2,19,67,71,21,61,15,56,49,25,48,28,32,51,40,20,33,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaabaaaaaa : Cert.bounded ad 59 12 [7,24,8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] = true := 
  combine 7 [24,8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] 58 11 cap_0aaaaaaabaaaaaaa cap_0aaaaaaabaaaaaab

private theorem cap_0aaaaaaabaaaaab : Cert.bounded ad 59 11 [7,24,8,53,14,2,19,67,71,21,63,15,49,72,25,46,48,28,10,32,44,51,33,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaabaaaaa : Cert.bounded ad 60 12 [4,7,24,8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] = true := 
  combine 4 [7,24,8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] 59 11 cap_0aaaaaaabaaaaaa cap_0aaaaaaabaaaaab

private theorem cap_0aaaaaaabaaaab : Cert.bounded ad 60 11 [4,7,24,8,64,53,19,67,71,61,15,56,72,25,46,48,28,26,10,32,51,40,33,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaabaaaa : Cert.bounded ad 61 12 [36,4,7,24,8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] = true := 
  combine 36 [4,7,24,8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] 60 11 cap_0aaaaaaabaaaaa cap_0aaaaaaabaaaab

private theorem cap_0aaaaaaabaaab : Cert.bounded ad 61 11 [36,4,7,24,64,53,2,19,67,71,21,63,15,56,49,72,46,28,10,32,51,40,20,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaabaaa : Cert.bounded ad 62 12 [38,36,4,7,24,8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] = true := 
  combine 38 [36,4,7,24,8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] 61 11 cap_0aaaaaaabaaaa cap_0aaaaaaabaaab

private theorem cap_0aaaaaaabaab : Cert.bounded ad 62 11 [38,4,7,24,8,64,14,2,19,67,71,21,63,61,15,49,48,28,26,10,32,44,40,20,33,41,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaabaa : Cert.bounded ad 63 12 [5,38,36,4,7,24,8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] = true := 
  combine 5 [38,36,4,7,24,8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] 62 11 cap_0aaaaaaabaaa cap_0aaaaaaabaab

private theorem cap_0aaaaaaababaa : Cert.bounded ad 61 11 [36,4,7,24,8,64,53,14,2,19,67,71,63,61,15,72,25,46,48,28,26,10,32,51,40,33,41,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaababab : Cert.bounded ad 61 10 [36,4,7,24,64,53,2,19,67,71,63,15,72,46,28,10,32,51,40,41,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaababa : Cert.bounded ad 62 11 [38,36,4,7,24,8,64,53,14,2,19,67,71,63,61,15,72,25,46,48,28,26,10,32,51,40,33,41,43,9] = true := 
  combine 38 [36,4,7,24,8,64,53,14,2,19,67,71,63,61,15,72,25,46,48,28,26,10,32,51,40,33,41,43,9] 61 10 cap_0aaaaaaababaa cap_0aaaaaaababab

private theorem cap_0aaaaaaababb : Cert.bounded ad 62 10 [38,4,7,24,8,64,14,2,19,67,71,63,61,15,48,28,26,10,32,40,33,41,43,9] = true := by decide +kernel

private theorem cap_0aaaaaaabab : Cert.bounded ad 63 11 [5,38,36,4,7,24,8,64,53,14,2,19,67,71,63,61,15,72,25,46,48,28,26,10,32,51,40,33,41,43,9] = true := 
  combine 5 [38,36,4,7,24,8,64,53,14,2,19,67,71,63,61,15,72,25,46,48,28,26,10,32,51,40,33,41,43,9] 62 10 cap_0aaaaaaababa cap_0aaaaaaababb

private theorem cap_0aaaaaaaba : Cert.bounded ad 64 12 [69,5,38,36,4,7,24,8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] = true := 
  combine 69 [5,38,36,4,7,24,8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] 63 11 cap_0aaaaaaabaa cap_0aaaaaaabab

private theorem cap_0aaaaaaabb : Cert.bounded ad 64 11 [69,5,38,36,4,7,24,8,64,53,14,2,19,67,21,63,15,56,49,72,25,46,26,10,32,51,40,20,43,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaab : Cert.bounded ad 65 12 [11,69,5,38,36,4,7,24,8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] = true := 
  combine 11 [69,5,38,36,4,7,24,8,64,53,14,2,19,67,71,21,63,61,15,56,49,72,25,46,48,28,26,10,32,44,51,40,20,33,41,43,30,9] 64 11 cap_0aaaaaaaba cap_0aaaaaaabb

private theorem cap_0aaaaaaa : Cert.bounded ad 66 13 [47,11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 47 [11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 65 12 cap_0aaaaaaaa cap_0aaaaaaab

private theorem cap_0aaaaaabaaaaaaa : Cert.bounded ad 59 12 [36,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,32,44,51,1,40,34,20,33,41,30,9] = true := by decide +kernel

private theorem cap_0aaaaaabaaaaaab : Cert.bounded ad 59 11 [36,4,23,7,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,44,51,1,34,33] = true := by decide +kernel

private theorem cap_0aaaaaabaaaaaa : Cert.bounded ad 60 12 [58,36,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,32,44,51,1,40,34,20,33,41,30,9] = true := 
  combine 58 [36,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,32,44,51,1,40,34,20,33,41,30,9] 59 11 cap_0aaaaaabaaaaaaa cap_0aaaaaabaaaaaab

private theorem cap_0aaaaaabaaaaab : Cert.bounded ad 60 11 [58,36,4,23,7,24,64,42,2,19,67,15,49,16,48,28,10,31,18,32,1,40,34,41,30,9] = true := by decide +kernel

private theorem cap_0aaaaaabaaaaa : Cert.bounded ad 61 12 [12,58,36,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,32,44,51,1,40,34,20,33,41,30,9] = true := 
  combine 12 [58,36,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,32,44,51,1,40,34,20,33,41,30,9] 60 11 cap_0aaaaaabaaaaaa cap_0aaaaaabaaaaab

private theorem cap_0aaaaaabaaaab : Cert.bounded ad 61 11 [12,58,36,4,7,24,64,42,2,19,67,71,21,63,15,49,16,28,10,31,18,32,51,1,40,34,20,41,30,9] = true := by decide +kernel

private theorem cap_0aaaaaabaaaa : Cert.bounded ad 62 12 [38,12,58,36,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,32,44,51,1,40,34,20,33,41,30,9] = true := 
  combine 38 [12,58,36,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,32,44,51,1,40,34,20,33,41,30,9] 61 11 cap_0aaaaaabaaaaa cap_0aaaaaabaaaab

private theorem cap_0aaaaaabaaaba : Cert.bounded ad 61 11 [12,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,48,28,10,31,18,32,44,1,40,34,20,33,41,30,9] = true := by decide +kernel

private theorem cap_0aaaaaabaaabb : Cert.bounded ad 61 10 [12,4,7,24,64,42,2,19,67,71,21,63,15,49,28,10,31,18,32,1,40,34,20,41,30,9] = true := by decide +kernel

private theorem cap_0aaaaaabaaab : Cert.bounded ad 62 11 [38,12,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,48,28,10,31,18,32,44,1,40,34,20,33,41,30,9] = true := 
  combine 38 [12,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,48,28,10,31,18,32,44,1,40,34,20,33,41,30,9] 61 10 cap_0aaaaaabaaaba cap_0aaaaaabaaabb

private theorem cap_0aaaaaabaaa : Cert.bounded ad 63 12 [5,38,12,58,36,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,32,44,51,1,40,34,20,33,41,30,9] = true := 
  combine 5 [38,12,58,36,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,32,44,51,1,40,34,20,33,41,30,9] 62 11 cap_0aaaaaabaaaa cap_0aaaaaabaaab

private theorem cap_0aaaaaabaab : Cert.bounded ad 63 11 [5,38,12,58,36,4,23,7,24,64,42,2,19,67,71,63,61,15,16,48,28,10,32,51,40,33,41,9] = true := by decide +kernel

private theorem cap_0aaaaaabaa : Cert.bounded ad 64 12 [69,5,38,12,58,36,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,32,44,51,1,40,34,20,33,41,30,9] = true := 
  combine 69 [5,38,12,58,36,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,32,44,51,1,40,34,20,33,41,30,9] 63 11 cap_0aaaaaabaaa cap_0aaaaaabaab

private theorem cap_0aaaaaabab : Cert.bounded ad 64 11 [69,5,38,12,58,36,4,7,24,64,2,19,67,21,63,15,49,16,10,31,18,32,51,1,40,20,30,9] = true := by decide +kernel

private theorem cap_0aaaaaaba : Cert.bounded ad 65 12 [11,69,5,38,12,58,36,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,32,44,51,1,40,34,20,33,41,30,9] = true := 
  combine 11 [69,5,38,12,58,36,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,32,44,51,1,40,34,20,33,41,30,9] 64 11 cap_0aaaaaabaa cap_0aaaaaabab

private theorem cap_0aaaaaabba : Cert.bounded ad 64 11 [69,5,38,36,4,7,24,64,2,19,67,71,21,63,61,15,49,48,28,10,32,44,51,40,20,33,41,30,9] = true := by decide +kernel

private theorem cap_0aaaaaabbb : Cert.bounded ad 64 10 [69,5,38,36,4,7,24,64,2,19,67,21,63,15,49,10,32,51,40,20,30,9] = true := by decide +kernel

private theorem cap_0aaaaaabb : Cert.bounded ad 65 11 [11,69,5,38,36,4,7,24,64,2,19,67,71,21,63,61,15,49,48,28,10,32,44,51,40,20,33,41,30,9] = true := 
  combine 11 [69,5,38,36,4,7,24,64,2,19,67,71,21,63,61,15,49,48,28,10,32,44,51,40,20,33,41,30,9] 64 10 cap_0aaaaaabba cap_0aaaaaabbb

private theorem cap_0aaaaaab : Cert.bounded ad 66 12 [47,11,69,5,38,12,58,36,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,32,44,51,1,40,34,20,33,41,30,9] = true := 
  combine 47 [11,69,5,38,12,58,36,4,23,7,24,64,42,2,19,67,71,21,63,61,15,49,16,48,28,10,31,18,32,44,51,1,40,34,20,33,41,30,9] 65 11 cap_0aaaaaaba cap_0aaaaaabb

private theorem cap_0aaaaaa : Cert.bounded ad 67 13 [35,47,11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 35 [47,11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 66 12 cap_0aaaaaaa cap_0aaaaaab

private theorem cap_0aaaaabaaaaaaaaaaa : Cert.bounded ad 56 12 [8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] = true := by decide +kernel

private theorem cap_0aaaaabaaaaaaaaaab : Cert.bounded ad 56 11 [8,64,53,14,42,71,21,63,61,15,56,49,72,16,48,28,26,31,18,44,40,34,20,41,43,30] = true := by decide +kernel

private theorem cap_0aaaaabaaaaaaaaaa : Cert.bounded ad 57 12 [24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] = true := 
  combine 24 [8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] 56 11 cap_0aaaaabaaaaaaaaaaa cap_0aaaaabaaaaaaaaaab

private theorem cap_0aaaaabaaaaaaaaab : Cert.bounded ad 57 11 [24,8,64,53,14,42,2,67,71,21,63,56,72,16,46,28,26,10,31,18,40,34,20,41,43] = true := by decide +kernel

private theorem cap_0aaaaabaaaaaaaaa : Cert.bounded ad 58 12 [6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] = true := 
  combine 6 [24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] 57 11 cap_0aaaaabaaaaaaaaaa cap_0aaaaabaaaaaaaaab

private theorem cap_0aaaaabaaaaaaaab : Cert.bounded ad 58 11 [6,24,8,64,14,42,2,67,71,21,63,61,16,48,28,26,10,31,18,44,40,34,20,41] = true := by decide +kernel

private theorem cap_0aaaaabaaaaaaaa : Cert.bounded ad 59 12 [23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] = true := 
  combine 23 [6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] 58 11 cap_0aaaaabaaaaaaaaa cap_0aaaaabaaaaaaaab

private theorem cap_0aaaaabaaaaaaab : Cert.bounded ad 59 11 [23,6,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,10,31,18,44,34] = true := by decide +kernel

private theorem cap_0aaaaabaaaaaaa : Cert.bounded ad 60 12 [58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] = true := 
  combine 58 [23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] 59 11 cap_0aaaaabaaaaaaaa cap_0aaaaabaaaaaaab

private theorem cap_0aaaaabaaaaaab : Cert.bounded ad 60 11 [58,23,6,24,8,64,53,14,42,2,67,15,49,72,16,46,48,28,26,10,31,18,40,34,41,43,30] = true := by decide +kernel

private theorem cap_0aaaaabaaaaaa : Cert.bounded ad 61 12 [12,58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] = true := 
  combine 12 [58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] 60 11 cap_0aaaaabaaaaaaa cap_0aaaaabaaaaaab

private theorem cap_0aaaaabaaaaab : Cert.bounded ad 61 11 [12,58,6,24,64,53,42,2,67,71,21,63,15,56,49,72,16,46,28,10,31,18,40,34,20,41,43,30] = true := by decide +kernel

private theorem cap_0aaaaabaaaaa : Cert.bounded ad 62 12 [38,12,58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] = true := 
  combine 38 [12,58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] 61 11 cap_0aaaaabaaaaaa cap_0aaaaabaaaaab

private theorem cap_0aaaaabaaaab : Cert.bounded ad 62 11 [38,12,23,6,24,8,64,14,42,2,67,71,21,63,61,15,49,48,28,26,10,31,18,44,40,34,20,41,43,30] = true := by decide +kernel

private theorem cap_0aaaaabaaaa : Cert.bounded ad 63 12 [5,38,12,58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] = true := 
  combine 5 [38,12,58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] 62 11 cap_0aaaaabaaaaa cap_0aaaaabaaaab

private theorem cap_0aaaaabaaab : Cert.bounded ad 63 11 [5,38,12,58,23,6,24,8,64,53,14,42,2,67,71,63,61,15,72,16,46,48,28,26,10,40,41,43] = true := by decide +kernel

private theorem cap_0aaaaabaaa : Cert.bounded ad 64 12 [69,5,38,12,58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] = true := 
  combine 69 [5,38,12,58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] 63 11 cap_0aaaaabaaaa cap_0aaaaabaaab

private theorem cap_0aaaaabaab : Cert.bounded ad 64 11 [69,5,38,12,58,6,24,8,64,53,14,2,67,21,63,15,56,49,72,16,46,26,10,31,18,40,20,43,30] = true := by decide +kernel

private theorem cap_0aaaaabaa : Cert.bounded ad 65 12 [11,69,5,38,12,58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] = true := 
  combine 11 [69,5,38,12,58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] 64 11 cap_0aaaaabaaa cap_0aaaaabaab

private theorem cap_0aaaaabab : Cert.bounded ad 65 11 [11,69,5,38,24,8,64,53,14,2,67,71,21,63,61,15,56,49,72,46,48,28,26,10,44,40,20,41,43,30] = true := by decide +kernel

private theorem cap_0aaaaaba : Cert.bounded ad 66 12 [47,11,69,5,38,12,58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] = true := 
  combine 47 [11,69,5,38,12,58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] 65 11 cap_0aaaaabaa cap_0aaaaabab

private theorem cap_0aaaaabbaa : Cert.bounded ad 64 11 [69,5,38,12,58,23,24,64,42,2,67,71,21,63,61,15,49,16,48,28,10,31,18,44,40,34,20,41,30] = true := by decide +kernel

private theorem cap_0aaaaabbab : Cert.bounded ad 64 10 [69,5,38,12,58,24,64,2,67,21,63,15,49,16,10,31,18,40,20,30] = true := by decide +kernel

private theorem cap_0aaaaabba : Cert.bounded ad 65 11 [11,69,5,38,12,58,23,24,64,42,2,67,71,21,63,61,15,49,16,48,28,10,31,18,44,40,34,20,41,30] = true := 
  combine 11 [69,5,38,12,58,23,24,64,42,2,67,71,21,63,61,15,49,16,48,28,10,31,18,44,40,34,20,41,30] 64 10 cap_0aaaaabbaa cap_0aaaaabbab

private theorem cap_0aaaaabbb : Cert.bounded ad 65 10 [11,69,5,38,24,64,2,67,71,21,63,61,15,49,48,28,10,44,40,20,41,30] = true := by decide +kernel

private theorem cap_0aaaaabb : Cert.bounded ad 66 11 [47,11,69,5,38,12,58,23,24,64,42,2,67,71,21,63,61,15,49,16,48,28,10,31,18,44,40,34,20,41,30] = true := 
  combine 47 [11,69,5,38,12,58,23,24,64,42,2,67,71,21,63,61,15,49,16,48,28,10,31,18,44,40,34,20,41,30] 65 10 cap_0aaaaabba cap_0aaaaabbb

private theorem cap_0aaaaab : Cert.bounded ad 67 12 [35,47,11,69,5,38,12,58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] = true := 
  combine 35 [47,11,69,5,38,12,58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,15,56,49,72,16,46,48,28,26,10,31,18,44,40,34,20,41,43,30] 66 11 cap_0aaaaaba cap_0aaaaabb

private theorem cap_0aaaaa : Cert.bounded ad 68 13 [70,35,47,11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 70 [35,47,11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 67 12 cap_0aaaaaa cap_0aaaaab

private theorem cap_0aaaabaaaaaaaaaaa : Cert.bounded ad 57 12 [6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] = true := by decide +kernel

private theorem cap_0aaaabaaaaaaaaaab : Cert.bounded ad 57 11 [6,24,8,64,67,71,21,63,61,25,16,48,52,28,26,10,31,18,32,44,51,40,34,20,41] = true := by decide +kernel

private theorem cap_0aaaabaaaaaaaaaa : Cert.bounded ad 58 12 [23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] = true := 
  combine 23 [6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] 57 11 cap_0aaaabaaaaaaaaaaa cap_0aaaabaaaaaaaaaab

private theorem cap_0aaaabaaaaaaaaab : Cert.bounded ad 58 11 [23,6,24,8,64,67,71,61,15,56,72,25,16,46,48,52,28,26,10,31,32,51,40,34,41,30] = true := by decide +kernel

private theorem cap_0aaaabaaaaaaaaa : Cert.bounded ad 59 12 [36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] = true := 
  combine 36 [23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] 58 11 cap_0aaaabaaaaaaaaaa cap_0aaaabaaaaaaaaab

private theorem cap_0aaaabaaaaaaaab : Cert.bounded ad 59 11 [36,23,6,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,10,31,18,44,51,34] = true := by decide +kernel

private theorem cap_0aaaabaaaaaaaa : Cert.bounded ad 60 12 [58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] = true := 
  combine 58 [36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] 59 11 cap_0aaaabaaaaaaaaa cap_0aaaabaaaaaaaab

private theorem cap_0aaaabaaaaaaab : Cert.bounded ad 60 11 [58,36,23,6,24,8,64,67,15,72,25,16,46,48,52,28,26,10,31,18,32,40,34,41,30] = true := by decide +kernel

private theorem cap_0aaaabaaaaaaa : Cert.bounded ad 61 12 [12,58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] = true := 
  combine 12 [58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] 60 11 cap_0aaaabaaaaaaaa cap_0aaaabaaaaaaab

private theorem cap_0aaaabaaaaaab : Cert.bounded ad 61 11 [12,58,36,6,24,64,67,71,21,63,15,56,72,16,46,52,28,10,31,18,32,51,40,34,20,41,30] = true := by decide +kernel

private theorem cap_0aaaabaaaaaa : Cert.bounded ad 62 12 [38,12,58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] = true := 
  combine 38 [12,58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] 61 11 cap_0aaaabaaaaaaa cap_0aaaabaaaaaab

private theorem cap_0aaaabaaaaab : Cert.bounded ad 62 11 [38,12,23,6,24,8,64,67,71,21,63,61,15,48,28,26,10,31,18,32,44,40,34,20,41,30] = true := by decide +kernel

private theorem cap_0aaaabaaaaa : Cert.bounded ad 63 12 [5,38,12,58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] = true := 
  combine 5 [38,12,58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] 62 11 cap_0aaaabaaaaaa cap_0aaaabaaaaab

private theorem cap_0aaaabaaaab : Cert.bounded ad 63 11 [5,38,12,58,36,23,6,24,8,64,67,71,63,61,15,72,25,16,46,48,52,28,26,10,32,51,40,41] = true := by decide +kernel

private theorem cap_0aaaabaaaa : Cert.bounded ad 64 12 [69,5,38,12,58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] = true := 
  combine 69 [5,38,12,58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] 63 11 cap_0aaaabaaaaa cap_0aaaabaaaab

private theorem cap_0aaaabaaab : Cert.bounded ad 64 11 [69,5,38,12,58,36,6,24,8,64,67,21,63,15,56,72,25,16,46,26,10,31,18,32,51,40,20,30] = true := by decide +kernel

private theorem cap_0aaaabaaa : Cert.bounded ad 65 12 [11,69,5,38,12,58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] = true := 
  combine 11 [69,5,38,12,58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] 64 11 cap_0aaaabaaaa cap_0aaaabaaab

private theorem cap_0aaaabaab : Cert.bounded ad 65 11 [11,69,5,38,36,24,8,64,67,71,21,63,61,15,56,72,25,46,48,28,26,10,32,44,51,40,20,41,30] = true := by decide +kernel

private theorem cap_0aaaabaa : Cert.bounded ad 66 12 [47,11,69,5,38,12,58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] = true := 
  combine 47 [11,69,5,38,12,58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] 65 11 cap_0aaaabaaa cap_0aaaabaab

private theorem cap_0aaaabab : Cert.bounded ad 66 11 [47,11,69,5,38,12,58,36,23,24,64,67,71,21,63,61,15,16,48,28,10,31,18,32,44,51,40,34,20,41,30] = true := by decide +kernel

private theorem cap_0aaaaba : Cert.bounded ad 67 12 [35,47,11,69,5,38,12,58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] = true := 
  combine 35 [47,11,69,5,38,12,58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] 66 11 cap_0aaaabaa cap_0aaaabab

private theorem cap_0aaaabbaa : Cert.bounded ad 65 11 [11,69,5,38,12,58,23,6,24,8,64,67,71,21,63,61,15,56,72,16,46,48,28,26,10,31,18,44,40,34,20,41,30] = true := by decide +kernel

private theorem cap_0aaaabbab : Cert.bounded ad 65 10 [11,69,5,38,24,8,64,67,71,21,63,61,15,56,72,46,48,28,26,10,44,40,20,41,30] = true := by decide +kernel

private theorem cap_0aaaabba : Cert.bounded ad 66 11 [47,11,69,5,38,12,58,23,6,24,8,64,67,71,21,63,61,15,56,72,16,46,48,28,26,10,31,18,44,40,34,20,41,30] = true := 
  combine 47 [11,69,5,38,12,58,23,6,24,8,64,67,71,21,63,61,15,56,72,16,46,48,28,26,10,31,18,44,40,34,20,41,30] 65 10 cap_0aaaabbaa cap_0aaaabbab

private theorem cap_0aaaabbb : Cert.bounded ad 66 10 [47,11,69,5,38,12,58,23,24,64,67,71,21,63,61,15,16,48,28,10,31,18,44,40,34,20,41,30] = true := by decide +kernel

private theorem cap_0aaaabb : Cert.bounded ad 67 11 [35,47,11,69,5,38,12,58,23,6,24,8,64,67,71,21,63,61,15,56,72,16,46,48,28,26,10,31,18,44,40,34,20,41,30] = true := 
  combine 35 [47,11,69,5,38,12,58,23,6,24,8,64,67,71,21,63,61,15,56,72,16,46,48,28,26,10,31,18,44,40,34,20,41,30] 66 10 cap_0aaaabba cap_0aaaabbb

private theorem cap_0aaaab : Cert.bounded ad 68 12 [70,35,47,11,69,5,38,12,58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] = true := 
  combine 70 [35,47,11,69,5,38,12,58,36,23,6,24,8,64,67,71,21,63,61,15,56,72,25,16,46,48,52,28,26,10,31,18,32,44,51,40,34,20,41,30] 67 11 cap_0aaaaba cap_0aaaabb

private theorem cap_0aaaa : Cert.bounded ad 69 13 [66,70,35,47,11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 66 [70,35,47,11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 68 12 cap_0aaaaa cap_0aaaab

private theorem cap_0aaabaaaaaaaaaaa : Cert.bounded ad 58 12 [24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] = true := by decide +kernel

private theorem cap_0aaabaaaaaaaaaab : Cert.bounded ad 58 11 [24,8,53,14,42,2,67,21,56,72,25,16,46,52,26,10,31,18,1,40,34,20,9] = true := by decide +kernel

private theorem cap_0aaabaaaaaaaaaa : Cert.bounded ad 59 12 [6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] = true := 
  combine 6 [24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] 58 11 cap_0aaabaaaaaaaaaaa cap_0aaabaaaaaaaaaab

private theorem cap_0aaabaaaaaaaaab : Cert.bounded ad 59 11 [6,24,8,53,14,42,2,67,21,61,15,56,49,25,16,48,52,31,51,1,40,34,20,33,30,9] = true := by decide +kernel

private theorem cap_0aaabaaaaaaaaa : Cert.bounded ad 60 12 [7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] = true := 
  combine 7 [6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] 59 11 cap_0aaabaaaaaaaaaa cap_0aaabaaaaaaaaab

private theorem cap_0aaabaaaaaaaab : Cert.bounded ad 60 11 [7,6,24,8,14,42,2,67,21,61,25,16,48,52,26,10,31,18,44,51,1,40,34,20,33,9] = true := by decide +kernel

private theorem cap_0aaabaaaaaaaa : Cert.bounded ad 61 12 [23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] = true := 
  combine 23 [7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] 60 11 cap_0aaabaaaaaaaaa cap_0aaabaaaaaaaab

private theorem cap_0aaabaaaaaaab : Cert.bounded ad 61 11 [23,7,6,24,8,53,14,42,2,67,21,15,49,72,25,16,46,48,52,10,18,44,51,1,34,33,30,9] = true := by decide +kernel

private theorem cap_0aaabaaaaaaa : Cert.bounded ad 62 12 [4,23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] = true := 
  combine 4 [23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] 61 11 cap_0aaabaaaaaaaa cap_0aaabaaaaaaab

private theorem cap_0aaabaaaaaab : Cert.bounded ad 62 11 [4,23,7,6,24,8,53,67,61,15,56,72,25,16,46,48,52,26,10,31,51,1,40,34,33,30,9] = true := by decide +kernel

private theorem cap_0aaabaaaaaa : Cert.bounded ad 63 12 [36,4,23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] = true := 
  combine 36 [4,23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] 62 11 cap_0aaabaaaaaaa cap_0aaabaaaaaab

private theorem cap_0aaabaaaaaba : Cert.bounded ad 62 11 [4,23,7,6,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,10,31,18,44,51,1,34,33] = true := by decide +kernel

private theorem cap_0aaabaaaaabb : Cert.bounded ad 62 10 [4,23,7,6,8,53,67,61,15,56,72,25,16,46,48,52,10,31,51,1,34,33] = true := by decide +kernel

private theorem cap_0aaabaaaaab : Cert.bounded ad 63 11 [36,4,23,7,6,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,10,31,18,44,51,1,34,33] = true := 
  combine 36 [4,23,7,6,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,10,31,18,44,51,1,34,33] 62 10 cap_0aaabaaaaaba cap_0aaabaaaaabb

private theorem cap_0aaabaaaaa : Cert.bounded ad 64 12 [58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] = true := 
  combine 58 [36,4,23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] 63 11 cap_0aaabaaaaaa cap_0aaabaaaaab

private theorem cap_0aaabaaaaba : Cert.bounded ad 63 11 [36,4,23,7,6,24,8,53,14,42,2,67,15,49,72,25,16,46,48,52,26,10,31,18,1,40,34,30,9] = true := by decide +kernel

private theorem cap_0aaabaaaabb : Cert.bounded ad 63 10 [36,4,23,7,6,8,53,14,42,2,67,15,49,72,25,16,46,48,52,10,31,18,1,34] = true := by decide +kernel

private theorem cap_0aaabaaaab : Cert.bounded ad 64 11 [58,36,4,23,7,6,24,8,53,14,42,2,67,15,49,72,25,16,46,48,52,26,10,31,18,1,40,34,30,9] = true := 
  combine 58 [36,4,23,7,6,24,8,53,14,42,2,67,15,49,72,25,16,46,48,52,26,10,31,18,1,40,34,30,9] 63 10 cap_0aaabaaaaba cap_0aaabaaaabb

private theorem cap_0aaabaaaa : Cert.bounded ad 65 12 [12,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] = true := 
  combine 12 [58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] 64 11 cap_0aaabaaaaa cap_0aaabaaaab

private theorem cap_0aaabaaab : Cert.bounded ad 65 11 [12,58,36,4,7,6,24,8,53,14,2,67,21,15,56,49,72,25,16,46,26,10,31,18,51,1,40,20,30,9] = true := by decide +kernel

private theorem cap_0aaabaaa : Cert.bounded ad 66 12 [11,12,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] = true := 
  combine 11 [12,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] 65 11 cap_0aaabaaaa cap_0aaabaaab

private theorem cap_0aaabaab : Cert.bounded ad 66 11 [11,12,58,36,4,23,7,24,42,2,67,21,61,15,49,16,48,10,31,18,44,51,1,40,34,20,33,30,9] = true := by decide +kernel

private theorem cap_0aaabaa : Cert.bounded ad 67 12 [35,11,12,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] = true := 
  combine 35 [11,12,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] 66 11 cap_0aaabaaa cap_0aaabaab

private theorem cap_0aaabab : Cert.bounded ad 67 11 [35,11,12,58,23,6,24,8,53,14,42,2,67,21,61,15,56,49,72,16,46,48,26,10,31,18,44,40,34,20,30] = true := by decide +kernel

private theorem cap_0aaaba : Cert.bounded ad 68 12 [70,35,11,12,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] = true := 
  combine 70 [35,11,12,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] 67 11 cap_0aaabaa cap_0aaabab

private theorem cap_0aaabb : Cert.bounded ad 68 11 [70,35,11,12,58,36,23,6,24,8,67,21,61,15,56,72,25,16,46,48,52,26,10,31,18,44,51,40,34,20,30] = true := by decide +kernel

private theorem cap_0aaab : Cert.bounded ad 69 12 [66,70,35,11,12,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] = true := 
  combine 66 [70,35,11,12,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,15,56,49,72,25,16,46,48,52,26,10,31,18,44,51,1,40,34,20,33,30,9] 68 11 cap_0aaaba cap_0aaabb

private theorem cap_0aaa : Cert.bounded ad 70 13 [13,66,70,35,47,11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 13 [66,70,35,47,11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 69 12 cap_0aaaa cap_0aaab

private theorem cap_0aabaaaaaaaaaaa : Cert.bounded ad 59 12 [7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := by decide +kernel

private theorem cap_0aabaaaaaaaaaab : Cert.bounded ad 59 11 [7,6,24,8,64,14,42,2,19,67,71,21,63,61,25,16,48,52,26,10,44,51,40,34,20,33,9] = true := by decide +kernel

private theorem cap_0aabaaaaaaaaaa : Cert.bounded ad 60 12 [23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 23 [7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 59 11 cap_0aabaaaaaaaaaaa cap_0aabaaaaaaaaaab

private theorem cap_0aabaaaaaaaaab : Cert.bounded ad 60 11 [23,7,6,24,8,53,14,42,2,19,67,71,21,63,49,72,25,16,46,48,52,10,44,51,34,33,9] = true := by decide +kernel

private theorem cap_0aabaaaaaaaaa : Cert.bounded ad 61 12 [4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 4 [23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 60 11 cap_0aabaaaaaaaaaa cap_0aabaaaaaaaaab

private theorem cap_0aabaaaaaaaab : Cert.bounded ad 61 11 [4,23,7,6,24,8,64,53,19,67,71,61,56,72,25,16,46,48,52,26,10,51,40,34,33,9] = true := by decide +kernel

private theorem cap_0aabaaaaaaaa : Cert.bounded ad 62 12 [36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 36 [4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 61 11 cap_0aabaaaaaaaaa cap_0aabaaaaaaaab

private theorem cap_0aabaaaaaaab : Cert.bounded ad 62 11 [36,4,23,7,6,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,10,44,51,34,33] = true := by decide +kernel

private theorem cap_0aabaaaaaaa : Cert.bounded ad 63 12 [58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 58 [36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 62 11 cap_0aabaaaaaaaa cap_0aabaaaaaaab

private theorem cap_0aabaaaaaaba : Cert.bounded ad 62 11 [36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,72,25,16,46,48,52,26,10,51,40,33,9] = true := by decide +kernel

private theorem cap_0aabaaaaaabb : Cert.bounded ad 62 10 [36,4,23,7,6,8,64,53,14,42,2,19,67,71,63,61,72,25,16,46,48,52,10,51,33] = true := by decide +kernel

private theorem cap_0aabaaaaaab : Cert.bounded ad 63 11 [58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,72,25,16,46,48,52,26,10,51,40,33,9] = true := 
  combine 58 [36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,63,61,72,25,16,46,48,52,26,10,51,40,33,9] 62 10 cap_0aabaaaaaaba cap_0aabaaaaaabb

private theorem cap_0aabaaaaaa : Cert.bounded ad 64 12 [69,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 69 [58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 63 11 cap_0aabaaaaaaa cap_0aabaaaaaab

private theorem cap_0aabaaaaab : Cert.bounded ad 64 11 [69,58,36,4,7,6,24,8,64,53,14,2,19,67,21,63,56,49,72,25,16,46,26,10,51,40,20,9] = true := by decide +kernel

private theorem cap_0aabaaaaa : Cert.bounded ad 65 12 [11,69,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 11 [69,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 64 11 cap_0aabaaaaaa cap_0aabaaaaab

private theorem cap_0aabaaaab : Cert.bounded ad 65 11 [11,69,36,4,7,24,8,64,53,14,2,19,67,71,21,63,61,56,49,72,25,46,48,26,10,44,51,40,20,33,9] = true := by decide +kernel

private theorem cap_0aabaaaa : Cert.bounded ad 66 12 [47,11,69,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 47 [11,69,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 65 11 cap_0aabaaaaa cap_0aabaaaab

private theorem cap_0aabaaab : Cert.bounded ad 66 11 [47,11,69,58,36,4,23,7,24,64,42,2,19,67,71,21,63,61,49,16,48,10,44,51,40,34,20,33,9] = true := by decide +kernel

private theorem cap_0aabaaa : Cert.bounded ad 67 12 [35,47,11,69,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 35 [47,11,69,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 66 11 cap_0aabaaaa cap_0aabaaab

private theorem cap_0aabaab : Cert.bounded ad 67 11 [35,47,11,69,58,23,6,24,8,64,53,14,42,2,67,71,21,63,61,56,49,72,16,46,48,26,10,44,40,34,20] = true := by decide +kernel

private theorem cap_0aabaa : Cert.bounded ad 68 12 [70,35,47,11,69,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 70 [35,47,11,69,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 67 11 cap_0aabaaa cap_0aabaab

private theorem cap_0aabab : Cert.bounded ad 68 11 [70,35,47,11,69,58,36,23,6,24,8,64,67,71,21,63,61,56,72,25,16,46,48,52,26,10,44,51,40,34,20] = true := by decide +kernel

private theorem cap_0aaba : Cert.bounded ad 69 12 [66,70,35,47,11,69,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 66 [70,35,47,11,69,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 68 11 cap_0aabaa cap_0aabab

private theorem cap_0aabbaaaaa : Cert.bounded ad 64 11 [36,4,23,7,6,24,8,53,14,42,2,67,21,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := by decide +kernel

private theorem cap_0aabbaaaab : Cert.bounded ad 64 10 [36,4,23,7,6,8,53,14,42,2,67,21,61,56,49,72,25,16,46,48,52,10,44,51,34,33] = true := by decide +kernel

private theorem cap_0aabbaaaa : Cert.bounded ad 65 11 [58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 58 [36,4,23,7,6,24,8,53,14,42,2,67,21,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 64 10 cap_0aabbaaaaa cap_0aabbaaaab

private theorem cap_0aabbaaab : Cert.bounded ad 65 10 [58,36,4,7,6,24,8,53,14,2,67,21,56,49,72,25,16,46,26,10,51,40,20,9] = true := by decide +kernel

private theorem cap_0aabbaaa : Cert.bounded ad 66 11 [11,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 11 [58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 65 10 cap_0aabbaaaa cap_0aabbaaab

private theorem cap_0aabbaab : Cert.bounded ad 66 10 [11,58,36,4,23,7,24,42,2,67,21,61,49,16,48,10,44,51,40,34,20,33,9] = true := by decide +kernel

private theorem cap_0aabbaa : Cert.bounded ad 67 11 [35,11,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 35 [11,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 66 10 cap_0aabbaaa cap_0aabbaab

private theorem cap_0aabbab : Cert.bounded ad 67 10 [35,11,58,23,6,24,8,53,14,42,2,67,21,61,56,49,72,16,46,48,26,10,44,40,34,20] = true := by decide +kernel

private theorem cap_0aabba : Cert.bounded ad 68 11 [70,35,11,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 70 [35,11,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 67 10 cap_0aabbaa cap_0aabbab

private theorem cap_0aabbb : Cert.bounded ad 68 10 [70,35,11,58,36,23,6,24,8,67,21,61,56,72,25,16,46,48,52,26,10,44,51,40,34,20] = true := by decide +kernel

private theorem cap_0aabb : Cert.bounded ad 69 11 [66,70,35,11,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 66 [70,35,11,58,36,4,23,7,6,24,8,53,14,42,2,67,21,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 68 10 cap_0aabba cap_0aabbb

private theorem cap_0aab : Cert.bounded ad 70 12 [13,66,70,35,47,11,69,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] = true := 
  combine 13 [66,70,35,47,11,69,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,56,49,72,25,16,46,48,52,26,10,44,51,40,34,20,33,9] 69 11 cap_0aaba cap_0aabb

private theorem cap_0aa : Cert.bounded ad 71 13 [54,13,66,70,35,47,11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 54 [13,66,70,35,47,11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 70 12 cap_0aaa cap_0aab

private theorem cap_0abaaaaaaaaaa : Cert.bounded ad 61 12 [58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := by decide +kernel

private theorem cap_0abaaaaaaaaab : Cert.bounded ad 61 11 [58,36,4,23,7,6,24,8,64,14,2,19,67,15,25,16,48,26,10,31,18,32,1,40,30,9] = true := by decide +kernel

private theorem cap_0abaaaaaaaaa : Cert.bounded ad 62 12 [12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 12 [58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] 61 11 cap_0abaaaaaaaaaa cap_0abaaaaaaaaab

private theorem cap_0abaaaaaaaab : Cert.bounded ad 62 11 [12,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,48,26,10,31,18,32,44,1,40,20,33,30,9] = true := by decide +kernel

private theorem cap_0abaaaaaaaa : Cert.bounded ad 63 12 [5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 5 [12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] 62 11 cap_0abaaaaaaaaa cap_0abaaaaaaaab

private theorem cap_0abaaaaaaab : Cert.bounded ad 63 11 [5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,63,61,15,25,16,48,26,10,32,51,40,33,9] = true := by decide +kernel

private theorem cap_0abaaaaaaa : Cert.bounded ad 64 12 [69,5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 69 [5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] 63 11 cap_0abaaaaaaaa cap_0abaaaaaaab

private theorem cap_0abaaaaaaba : Cert.bounded ad 63 11 [5,12,58,36,4,7,6,24,8,64,14,2,19,67,21,63,15,25,16,26,10,31,18,32,51,1,40,20,30,9] = true := by decide +kernel

private theorem cap_0abaaaaaabb : Cert.bounded ad 63 10 [5,12,58,36,4,7,6,24,8,64,14,2,19,67,63,15,25,16,26,10,32,51,40,9] = true := by decide +kernel

private theorem cap_0abaaaaaab : Cert.bounded ad 64 11 [69,5,12,58,36,4,7,6,24,8,64,14,2,19,67,21,63,15,25,16,26,10,31,18,32,51,1,40,20,30,9] = true := 
  combine 69 [5,12,58,36,4,7,6,24,8,64,14,2,19,67,21,63,15,25,16,26,10,31,18,32,51,1,40,20,30,9] 63 10 cap_0abaaaaaaba cap_0abaaaaaabb

private theorem cap_0abaaaaaa : Cert.bounded ad 65 12 [11,69,5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 11 [69,5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] 64 11 cap_0abaaaaaaa cap_0abaaaaaab

private theorem cap_0abaaaaab : Cert.bounded ad 65 11 [11,69,5,36,4,7,24,8,64,14,2,19,67,21,63,61,15,25,48,26,10,32,44,51,40,20,33,30,9] = true := by decide +kernel

private theorem cap_0abaaaaa : Cert.bounded ad 66 12 [47,11,69,5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 47 [11,69,5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] 65 11 cap_0abaaaaaa cap_0abaaaaab

private theorem cap_0abaaaaba : Cert.bounded ad 65 11 [11,69,5,12,58,36,4,23,7,24,64,2,19,67,21,63,61,15,16,48,10,31,18,32,44,51,1,40,20,33,30,9] = true := by decide +kernel

private theorem cap_0abaaaabb : Cert.bounded ad 65 10 [11,69,5,36,4,7,24,64,2,19,67,21,63,61,15,48,10,32,44,51,40,20,33,30,9] = true := by decide +kernel

private theorem cap_0abaaaab : Cert.bounded ad 66 11 [47,11,69,5,12,58,36,4,23,7,24,64,2,19,67,21,63,61,15,16,48,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 47 [11,69,5,12,58,36,4,23,7,24,64,2,19,67,21,63,61,15,16,48,10,31,18,32,44,51,1,40,20,33,30,9] 65 10 cap_0abaaaaba cap_0abaaaabb

private theorem cap_0abaaaa : Cert.bounded ad 67 12 [35,47,11,69,5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 35 [47,11,69,5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] 66 11 cap_0abaaaaa cap_0abaaaab

private theorem cap_0abaaab : Cert.bounded ad 67 11 [35,47,11,69,5,12,58,23,6,24,8,64,14,2,67,21,63,61,15,16,48,26,10,31,18,44,40,20,30] = true := by decide +kernel

private theorem cap_0abaaa : Cert.bounded ad 68 12 [70,35,47,11,69,5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 70 [35,47,11,69,5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] 67 11 cap_0abaaaa cap_0abaaab

private theorem cap_0abaaba : Cert.bounded ad 67 11 [35,47,11,69,5,12,58,36,23,6,24,8,64,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,40,20,30] = true := by decide +kernel

private theorem cap_0abaabb : Cert.bounded ad 67 10 [35,47,11,69,5,12,58,23,6,24,8,64,67,21,63,61,15,16,48,26,10,31,18,44,40,20,30] = true := by decide +kernel

private theorem cap_0abaab : Cert.bounded ad 68 11 [70,35,47,11,69,5,12,58,36,23,6,24,8,64,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,40,20,30] = true := 
  combine 70 [35,47,11,69,5,12,58,36,23,6,24,8,64,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,40,20,30] 67 10 cap_0abaaba cap_0abaabb

private theorem cap_0abaa : Cert.bounded ad 69 12 [66,70,35,47,11,69,5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 66 [70,35,47,11,69,5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] 68 11 cap_0abaaa cap_0abaab

private theorem cap_0ababaaaa : Cert.bounded ad 65 11 [12,58,36,4,23,7,6,24,8,14,2,67,21,61,15,25,16,48,26,10,31,18,44,51,1,40,20,33,30,9] = true := by decide +kernel

private theorem cap_0ababaaab : Cert.bounded ad 65 10 [12,58,36,4,7,6,24,8,14,2,67,21,15,25,16,26,10,31,18,51,1,40,20,30,9] = true := by decide +kernel

private theorem cap_0ababaaa : Cert.bounded ad 66 11 [11,12,58,36,4,23,7,6,24,8,14,2,67,21,61,15,25,16,48,26,10,31,18,44,51,1,40,20,33,30,9] = true := 
  combine 11 [12,58,36,4,23,7,6,24,8,14,2,67,21,61,15,25,16,48,26,10,31,18,44,51,1,40,20,33,30,9] 65 10 cap_0ababaaaa cap_0ababaaab

private theorem cap_0ababaab : Cert.bounded ad 66 10 [11,12,58,36,4,23,7,24,2,67,21,61,15,16,48,10,31,18,44,51,1,40,20,33,30,9] = true := by decide +kernel

private theorem cap_0ababaa : Cert.bounded ad 67 11 [35,11,12,58,36,4,23,7,6,24,8,14,2,67,21,61,15,25,16,48,26,10,31,18,44,51,1,40,20,33,30,9] = true := 
  combine 35 [11,12,58,36,4,23,7,6,24,8,14,2,67,21,61,15,25,16,48,26,10,31,18,44,51,1,40,20,33,30,9] 66 10 cap_0ababaaa cap_0ababaab

private theorem cap_0ababab : Cert.bounded ad 67 10 [35,11,12,58,23,6,24,8,14,2,67,21,61,15,16,48,26,10,31,18,44,40,20,30] = true := by decide +kernel

private theorem cap_0ababa : Cert.bounded ad 68 11 [70,35,11,12,58,36,4,23,7,6,24,8,14,2,67,21,61,15,25,16,48,26,10,31,18,44,51,1,40,20,33,30,9] = true := 
  combine 70 [35,11,12,58,36,4,23,7,6,24,8,14,2,67,21,61,15,25,16,48,26,10,31,18,44,51,1,40,20,33,30,9] 67 10 cap_0ababaa cap_0ababab

private theorem cap_0ababb : Cert.bounded ad 68 10 [70,35,11,12,58,36,23,6,24,8,67,21,61,15,25,16,48,26,10,31,18,44,51,40,20,30] = true := by decide +kernel

private theorem cap_0abab : Cert.bounded ad 69 11 [66,70,35,11,12,58,36,4,23,7,6,24,8,14,2,67,21,61,15,25,16,48,26,10,31,18,44,51,1,40,20,33,30,9] = true := 
  combine 66 [70,35,11,12,58,36,4,23,7,6,24,8,14,2,67,21,61,15,25,16,48,26,10,31,18,44,51,1,40,20,33,30,9] 68 10 cap_0ababa cap_0ababb

private theorem cap_0aba : Cert.bounded ad 70 12 [13,66,70,35,47,11,69,5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 13 [66,70,35,47,11,69,5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] 69 11 cap_0abaa cap_0abab

private theorem cap_0abbaaaaa : Cert.bounded ad 65 11 [11,69,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,25,16,48,26,10,44,51,40,20,33,9] = true := by decide +kernel

private theorem cap_0abbaaaab : Cert.bounded ad 65 10 [11,69,36,4,7,24,8,64,14,2,19,67,21,63,61,25,48,26,10,44,51,40,20,33,9] = true := by decide +kernel

private theorem cap_0abbaaaa : Cert.bounded ad 66 11 [47,11,69,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,25,16,48,26,10,44,51,40,20,33,9] = true := 
  combine 47 [11,69,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,25,16,48,26,10,44,51,40,20,33,9] 65 10 cap_0abbaaaaa cap_0abbaaaab

private theorem cap_0abbaaab : Cert.bounded ad 66 10 [47,11,69,58,36,4,23,7,24,64,2,19,67,21,63,61,16,48,10,44,51,40,20,33,9] = true := by decide +kernel

private theorem cap_0abbaaa : Cert.bounded ad 67 11 [35,47,11,69,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,25,16,48,26,10,44,51,40,20,33,9] = true := 
  combine 35 [47,11,69,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,25,16,48,26,10,44,51,40,20,33,9] 66 10 cap_0abbaaaa cap_0abbaaab

private theorem cap_0abbaab : Cert.bounded ad 67 10 [35,47,11,69,58,23,6,24,8,64,14,2,67,21,63,61,16,48,26,10,44,40,20] = true := by decide +kernel

private theorem cap_0abbaa : Cert.bounded ad 68 11 [70,35,47,11,69,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,25,16,48,26,10,44,51,40,20,33,9] = true := 
  combine 70 [35,47,11,69,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,25,16,48,26,10,44,51,40,20,33,9] 67 10 cap_0abbaaa cap_0abbaab

private theorem cap_0abbab : Cert.bounded ad 68 10 [70,35,47,11,69,58,36,23,6,24,8,64,67,21,63,61,25,16,48,26,10,44,51,40,20] = true := by decide +kernel

private theorem cap_0abba : Cert.bounded ad 69 11 [66,70,35,47,11,69,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,25,16,48,26,10,44,51,40,20,33,9] = true := 
  combine 66 [70,35,47,11,69,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,25,16,48,26,10,44,51,40,20,33,9] 68 10 cap_0abbaa cap_0abbab

private theorem cap_0abbb : Cert.bounded ad 69 10 [66,70,35,11,58,36,4,23,7,6,24,8,14,2,67,21,61,25,16,48,26,10,44,51,40,20,33,9] = true := by decide +kernel

private theorem cap_0abb : Cert.bounded ad 70 11 [13,66,70,35,47,11,69,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,25,16,48,26,10,44,51,40,20,33,9] = true := 
  combine 13 [66,70,35,47,11,69,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,25,16,48,26,10,44,51,40,20,33,9] 69 10 cap_0abba cap_0abbb

private theorem cap_0ab : Cert.bounded ad 71 12 [54,13,66,70,35,47,11,69,5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 54 [13,66,70,35,47,11,69,5,12,58,36,4,23,7,6,24,8,64,14,2,19,67,21,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] 70 11 cap_0aba cap_0abb

private theorem cap_0a : Cert.bounded ad 72 13 [3,54,13,66,70,35,47,11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] = true := 
  combine 3 [54,13,66,70,35,47,11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 71 12 cap_0aa cap_0ab

private theorem cap_0baaaaaaaaaaaaaa : Cert.bounded ad 58 12 [64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] = true := by decide +kernel

private theorem cap_0baaaaaaaaaaaaab : Cert.bounded ad 58 11 [64,53,14,63,61,15,56,49,72,25,16,48,26,31,18,32,44,51,40,20,41,43,30,9] = true := by decide +kernel

private theorem cap_0baaaaaaaaaaaaa : Cert.bounded ad 59 12 [24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] = true := 
  combine 24 [64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] 58 11 cap_0baaaaaaaaaaaaaa cap_0baaaaaaaaaaaaab

private theorem cap_0baaaaaaaaaaaab : Cert.bounded ad 59 11 [24,64,53,19,61,15,56,72,25,16,46,48,26,10,31,32,51,1,40,33,41,43,30,9] = true := by decide +kernel

private theorem cap_0baaaaaaaaaaaa : Cert.bounded ad 60 12 [36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] = true := 
  combine 36 [24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] 59 11 cap_0baaaaaaaaaaaaa cap_0baaaaaaaaaaaab

private theorem cap_0baaaaaaaaaaab : Cert.bounded ad 60 11 [36,24,64,53,14,2,19,15,49,72,25,16,46,48,26,10,31,18,32,1,40,41,43,30,9] = true := by decide +kernel

private theorem cap_0baaaaaaaaaaa : Cert.bounded ad 61 12 [12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] = true := 
  combine 12 [36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] 60 11 cap_0baaaaaaaaaaaa cap_0baaaaaaaaaaab

private theorem cap_0baaaaaaaaaab : Cert.bounded ad 61 11 [12,36,24,64,53,2,19,63,15,56,49,72,16,46,10,31,18,32,51,1,40,20,41,43,30,9] = true := by decide +kernel

private theorem cap_0baaaaaaaaaa : Cert.bounded ad 62 12 [38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] = true := 
  combine 38 [12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] 61 11 cap_0baaaaaaaaaaa cap_0baaaaaaaaaab

private theorem cap_0baaaaaaaaab : Cert.bounded ad 62 11 [38,12,24,64,14,2,19,63,61,15,49,48,26,10,31,18,32,44,1,40,20,33,41,43,30,9] = true := by decide +kernel

private theorem cap_0baaaaaaaaa : Cert.bounded ad 63 12 [5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] = true := 
  combine 5 [38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] 62 11 cap_0baaaaaaaaaa cap_0baaaaaaaaab

private theorem cap_0baaaaaaaab : Cert.bounded ad 63 11 [5,38,12,36,24,64,53,14,2,19,63,61,15,72,25,16,46,48,26,10,32,51,40,33,41,43,9] = true := by decide +kernel

private theorem cap_0baaaaaaaa : Cert.bounded ad 64 12 [69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] = true := 
  combine 69 [5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] 63 11 cap_0baaaaaaaaa cap_0baaaaaaaab

private theorem cap_0baaaaaaabaaa : Cert.bounded ad 61 11 [12,36,24,64,53,14,2,19,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] = true := by decide +kernel

private theorem cap_0baaaaaaabaab : Cert.bounded ad 61 10 [12,36,24,64,53,2,19,63,15,56,49,72,16,46,10,31,18,32,51,1,40,20,43,30,9] = true := by decide +kernel

private theorem cap_0baaaaaaabaa : Cert.bounded ad 62 11 [38,12,36,24,64,53,14,2,19,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] = true := 
  combine 38 [12,36,24,64,53,14,2,19,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] 61 10 cap_0baaaaaaabaaa cap_0baaaaaaabaab

private theorem cap_0baaaaaaabab : Cert.bounded ad 62 10 [38,12,24,64,14,2,19,63,15,49,26,10,31,18,32,1,40,20,43,30,9] = true := by decide +kernel

private theorem cap_0baaaaaaaba : Cert.bounded ad 63 11 [5,38,12,36,24,64,53,14,2,19,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] = true := 
  combine 5 [38,12,36,24,64,53,14,2,19,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] 62 10 cap_0baaaaaaabaa cap_0baaaaaaabab

private theorem cap_0baaaaaaabb : Cert.bounded ad 63 10 [5,38,12,36,24,64,53,14,2,19,63,15,72,25,16,46,26,10,32,51,40,43,9] = true := by decide +kernel

private theorem cap_0baaaaaaab : Cert.bounded ad 64 11 [69,5,38,12,36,24,64,53,14,2,19,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] = true := 
  combine 69 [5,38,12,36,24,64,53,14,2,19,63,15,56,49,72,25,16,46,26,10,31,18,32,51,1,40,20,43,30,9] 63 10 cap_0baaaaaaaba cap_0baaaaaaabb

private theorem cap_0baaaaaaa : Cert.bounded ad 65 12 [11,69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] = true := 
  combine 11 [69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] 64 11 cap_0baaaaaaaa cap_0baaaaaaab

private theorem cap_0baaaaaabaa : Cert.bounded ad 63 11 [5,38,36,24,64,53,14,2,19,63,61,15,56,49,72,25,46,48,26,10,32,44,51,40,20,33,41,43,30,9] = true := by decide +kernel

private theorem cap_0baaaaaabab : Cert.bounded ad 63 10 [5,38,36,24,64,53,14,2,19,63,61,15,72,25,46,48,26,10,32,51,40,33,41,43,9] = true := by decide +kernel

private theorem cap_0baaaaaaba : Cert.bounded ad 64 11 [69,5,38,36,24,64,53,14,2,19,63,61,15,56,49,72,25,46,48,26,10,32,44,51,40,20,33,41,43,30,9] = true := 
  combine 69 [5,38,36,24,64,53,14,2,19,63,61,15,56,49,72,25,46,48,26,10,32,44,51,40,20,33,41,43,30,9] 63 10 cap_0baaaaaabaa cap_0baaaaaabab

private theorem cap_0baaaaaabb : Cert.bounded ad 64 10 [69,5,38,36,24,64,53,14,2,19,63,15,56,49,72,25,46,26,10,32,51,40,20,43,30,9] = true := by decide +kernel

private theorem cap_0baaaaaab : Cert.bounded ad 65 11 [11,69,5,38,36,24,64,53,14,2,19,63,61,15,56,49,72,25,46,48,26,10,32,44,51,40,20,33,41,43,30,9] = true := 
  combine 11 [69,5,38,36,24,64,53,14,2,19,63,61,15,56,49,72,25,46,48,26,10,32,44,51,40,20,33,41,43,30,9] 64 10 cap_0baaaaaaba cap_0baaaaaabb

private theorem cap_0baaaaaa : Cert.bounded ad 66 12 [47,11,69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] = true := 
  combine 47 [11,69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] 65 11 cap_0baaaaaaa cap_0baaaaaab

private theorem cap_0baaaaab : Cert.bounded ad 66 11 [47,11,69,5,38,12,36,24,64,2,19,63,61,15,49,16,48,10,31,18,32,44,51,1,40,20,33,41,30,9] = true := by decide +kernel

private theorem cap_0baaaaa : Cert.bounded ad 67 12 [35,47,11,69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] = true := 
  combine 35 [47,11,69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] 66 11 cap_0baaaaaa cap_0baaaaab

private theorem cap_0baaaabaaa : Cert.bounded ad 64 11 [69,5,38,12,24,64,53,14,2,63,61,15,56,49,72,16,46,48,26,10,31,18,44,40,20,41,43,30] = true := by decide +kernel

private theorem cap_0baaaabaab : Cert.bounded ad 64 10 [69,5,38,12,24,64,53,14,2,63,15,56,49,72,16,46,26,10,31,18,40,20,43,30] = true := by decide +kernel

private theorem cap_0baaaabaa : Cert.bounded ad 65 11 [11,69,5,38,12,24,64,53,14,2,63,61,15,56,49,72,16,46,48,26,10,31,18,44,40,20,41,43,30] = true := 
  combine 11 [69,5,38,12,24,64,53,14,2,63,61,15,56,49,72,16,46,48,26,10,31,18,44,40,20,41,43,30] 64 10 cap_0baaaabaaa cap_0baaaabaab

private theorem cap_0baaaabab : Cert.bounded ad 65 10 [11,69,5,38,24,64,53,14,2,63,61,15,56,49,72,46,48,26,10,44,40,20,41,43,30] = true := by decide +kernel

private theorem cap_0baaaaba : Cert.bounded ad 66 11 [47,11,69,5,38,12,24,64,53,14,2,63,61,15,56,49,72,16,46,48,26,10,31,18,44,40,20,41,43,30] = true := 
  combine 47 [11,69,5,38,12,24,64,53,14,2,63,61,15,56,49,72,16,46,48,26,10,31,18,44,40,20,41,43,30] 65 10 cap_0baaaabaa cap_0baaaabab

private theorem cap_0baaaabb : Cert.bounded ad 66 10 [47,11,69,5,38,12,24,64,2,63,61,15,49,16,48,10,31,18,44,40,20,41,30] = true := by decide +kernel

private theorem cap_0baaaab : Cert.bounded ad 67 11 [35,47,11,69,5,38,12,24,64,53,14,2,63,61,15,56,49,72,16,46,48,26,10,31,18,44,40,20,41,43,30] = true := 
  combine 35 [47,11,69,5,38,12,24,64,53,14,2,63,61,15,56,49,72,16,46,48,26,10,31,18,44,40,20,41,43,30] 66 10 cap_0baaaaba cap_0baaaabb

private theorem cap_0baaaa : Cert.bounded ad 68 12 [70,35,47,11,69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] = true := 
  combine 70 [35,47,11,69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] 67 11 cap_0baaaaa cap_0baaaab

private theorem cap_0baaabaaa : Cert.bounded ad 65 11 [11,69,5,38,12,36,24,64,63,61,15,56,72,25,16,46,48,26,10,31,18,32,44,51,40,20,41,30] = true := by decide +kernel

private theorem cap_0baaabaab : Cert.bounded ad 65 10 [11,69,5,38,36,24,64,63,61,15,56,72,25,46,48,26,10,32,44,51,40,20,41,30] = true := by decide +kernel

private theorem cap_0baaabaa : Cert.bounded ad 66 11 [47,11,69,5,38,12,36,24,64,63,61,15,56,72,25,16,46,48,26,10,31,18,32,44,51,40,20,41,30] = true := 
  combine 47 [11,69,5,38,12,36,24,64,63,61,15,56,72,25,16,46,48,26,10,31,18,32,44,51,40,20,41,30] 65 10 cap_0baaabaaa cap_0baaabaab

private theorem cap_0baaabab : Cert.bounded ad 66 10 [47,11,69,5,38,12,36,24,64,63,61,15,16,48,10,31,18,32,44,51,40,20,41,30] = true := by decide +kernel

private theorem cap_0baaaba : Cert.bounded ad 67 11 [35,47,11,69,5,38,12,36,24,64,63,61,15,56,72,25,16,46,48,26,10,31,18,32,44,51,40,20,41,30] = true := 
  combine 35 [47,11,69,5,38,12,36,24,64,63,61,15,56,72,25,16,46,48,26,10,31,18,32,44,51,40,20,41,30] 66 10 cap_0baaabaa cap_0baaabab

private theorem cap_0baaabb : Cert.bounded ad 67 10 [35,47,11,69,5,38,12,24,64,63,61,15,56,72,16,46,48,26,10,31,18,44,40,20,41,30] = true := by decide +kernel

private theorem cap_0baaab : Cert.bounded ad 68 11 [70,35,47,11,69,5,38,12,36,24,64,63,61,15,56,72,25,16,46,48,26,10,31,18,32,44,51,40,20,41,30] = true := 
  combine 70 [35,47,11,69,5,38,12,36,24,64,63,61,15,56,72,25,16,46,48,26,10,31,18,32,44,51,40,20,41,30] 67 10 cap_0baaaba cap_0baaabb

private theorem cap_0baaa : Cert.bounded ad 69 12 [66,70,35,47,11,69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] = true := 
  combine 66 [70,35,47,11,69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] 68 11 cap_0baaaa cap_0baaab

private theorem cap_0baabaaaa : Cert.bounded ad 65 11 [12,36,24,53,14,2,61,15,56,49,72,25,16,46,48,26,10,31,18,44,51,1,40,20,33,30,9] = true := by decide +kernel

private theorem cap_0baabaaab : Cert.bounded ad 65 10 [12,36,24,53,14,2,15,56,49,72,25,16,46,26,10,31,18,51,1,40,20,30,9] = true := by decide +kernel

private theorem cap_0baabaaa : Cert.bounded ad 66 11 [11,12,36,24,53,14,2,61,15,56,49,72,25,16,46,48,26,10,31,18,44,51,1,40,20,33,30,9] = true := 
  combine 11 [12,36,24,53,14,2,61,15,56,49,72,25,16,46,48,26,10,31,18,44,51,1,40,20,33,30,9] 65 10 cap_0baabaaaa cap_0baabaaab

private theorem cap_0baabaab : Cert.bounded ad 66 10 [11,12,36,24,2,61,15,49,16,48,10,31,18,44,51,1,40,20,33,30,9] = true := by decide +kernel

private theorem cap_0baabaa : Cert.bounded ad 67 11 [35,11,12,36,24,53,14,2,61,15,56,49,72,25,16,46,48,26,10,31,18,44,51,1,40,20,33,30,9] = true := 
  combine 35 [11,12,36,24,53,14,2,61,15,56,49,72,25,16,46,48,26,10,31,18,44,51,1,40,20,33,30,9] 66 10 cap_0baabaaa cap_0baabaab

private theorem cap_0baabab : Cert.bounded ad 67 10 [35,11,12,24,53,14,2,61,15,56,49,72,16,46,48,26,10,31,18,44,40,20,30] = true := by decide +kernel

private theorem cap_0baaba : Cert.bounded ad 68 11 [70,35,11,12,36,24,53,14,2,61,15,56,49,72,25,16,46,48,26,10,31,18,44,51,1,40,20,33,30,9] = true := 
  combine 70 [35,11,12,36,24,53,14,2,61,15,56,49,72,25,16,46,48,26,10,31,18,44,51,1,40,20,33,30,9] 67 10 cap_0baabaa cap_0baabab

private theorem cap_0baabb : Cert.bounded ad 68 10 [70,35,11,12,36,24,61,15,56,72,25,16,46,48,26,10,31,18,44,51,40,20,30] = true := by decide +kernel

private theorem cap_0baab : Cert.bounded ad 69 11 [66,70,35,11,12,36,24,53,14,2,61,15,56,49,72,25,16,46,48,26,10,31,18,44,51,1,40,20,33,30,9] = true := 
  combine 66 [70,35,11,12,36,24,53,14,2,61,15,56,49,72,25,16,46,48,26,10,31,18,44,51,1,40,20,33,30,9] 68 10 cap_0baaba cap_0baabb

private theorem cap_0baa : Cert.bounded ad 70 12 [13,66,70,35,47,11,69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] = true := 
  combine 13 [66,70,35,47,11,69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] 69 11 cap_0baaa cap_0baab

private theorem cap_0baba : Cert.bounded ad 69 11 [66,70,35,47,11,69,36,24,64,53,14,2,19,63,61,56,49,72,25,16,46,48,26,10,44,51,40,20,33,9] = true := by decide +kernel

private theorem cap_0babb : Cert.bounded ad 69 10 [66,70,35,11,36,24,53,14,2,61,56,49,72,25,16,46,48,26,10,44,51,40,20,33,9] = true := by decide +kernel

private theorem cap_0bab : Cert.bounded ad 70 11 [13,66,70,35,47,11,69,36,24,64,53,14,2,19,63,61,56,49,72,25,16,46,48,26,10,44,51,40,20,33,9] = true := 
  combine 13 [66,70,35,47,11,69,36,24,64,53,14,2,19,63,61,56,49,72,25,16,46,48,26,10,44,51,40,20,33,9] 69 10 cap_0baba cap_0babb

private theorem cap_0ba : Cert.bounded ad 71 12 [54,13,66,70,35,47,11,69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] = true := 
  combine 54 [13,66,70,35,47,11,69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] 70 11 cap_0baa cap_0bab

private theorem cap_0bbaaaaa : Cert.bounded ad 66 11 [47,11,69,5,12,36,24,64,14,2,19,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := by decide +kernel

private theorem cap_0bbaaaab : Cert.bounded ad 66 10 [47,11,69,5,12,36,24,64,2,19,63,61,15,16,48,10,31,18,32,44,51,1,40,20,33,30,9] = true := by decide +kernel

private theorem cap_0bbaaaa : Cert.bounded ad 67 11 [35,47,11,69,5,12,36,24,64,14,2,19,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 35 [47,11,69,5,12,36,24,64,14,2,19,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] 66 10 cap_0bbaaaaa cap_0bbaaaab

private theorem cap_0bbaaab : Cert.bounded ad 67 10 [35,47,11,69,5,12,24,64,14,2,63,61,15,16,48,26,10,31,18,44,40,20,30] = true := by decide +kernel

private theorem cap_0bbaaa : Cert.bounded ad 68 11 [70,35,47,11,69,5,12,36,24,64,14,2,19,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 70 [35,47,11,69,5,12,36,24,64,14,2,19,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] 67 10 cap_0bbaaaa cap_0bbaaab

private theorem cap_0bbaab : Cert.bounded ad 68 10 [70,35,47,11,69,5,12,36,24,64,63,61,15,25,16,48,26,10,31,18,32,44,51,40,20,30] = true := by decide +kernel

private theorem cap_0bbaa : Cert.bounded ad 69 11 [66,70,35,47,11,69,5,12,36,24,64,14,2,19,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 66 [70,35,47,11,69,5,12,36,24,64,14,2,19,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] 68 10 cap_0bbaaa cap_0bbaab

private theorem cap_0bbab : Cert.bounded ad 69 10 [66,70,35,11,12,36,24,14,2,61,15,25,16,48,26,10,31,18,44,51,1,40,20,33,30,9] = true := by decide +kernel

private theorem cap_0bba : Cert.bounded ad 70 11 [13,66,70,35,47,11,69,5,12,36,24,64,14,2,19,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 13 [66,70,35,47,11,69,5,12,36,24,64,14,2,19,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] 69 10 cap_0bbaa cap_0bbab

private theorem cap_0bbb : Cert.bounded ad 70 10 [13,66,70,35,47,11,69,36,24,64,14,2,19,63,61,25,16,48,26,10,44,51,40,20,33,9] = true := by decide +kernel

private theorem cap_0bb : Cert.bounded ad 71 11 [54,13,66,70,35,47,11,69,5,12,36,24,64,14,2,19,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] = true := 
  combine 54 [13,66,70,35,47,11,69,5,12,36,24,64,14,2,19,63,61,15,25,16,48,26,10,31,18,32,44,51,1,40,20,33,30,9] 70 10 cap_0bba cap_0bbb

private theorem cap_0b : Cert.bounded ad 72 12 [3,54,13,66,70,35,47,11,69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] = true := 
  combine 3 [54,13,66,70,35,47,11,69,5,38,12,36,24,64,53,14,2,19,63,61,15,56,49,72,25,16,46,48,26,10,31,18,32,44,51,1,40,20,33,41,43,30,9] 71 11 cap_0ba cap_0bb

theorem cap_0 : Cert.bounded ad 73 13 (adTail 0) = true := 
  combine 37 [3,54,13,66,70,35,47,11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9] 72 12 cap_0a cap_0b

end E151Witness73
#print axioms E151Witness73.cap_0
