from fractions import Fraction
from pathlib import Path
import json
N=64
b=[Fraction(1),Fraction(1)]
s=[0,0]
for d in range(2,N+1):
    vals=[((b[a]+b[d-a])/(1+b[a]+b[d-a]),a) for a in range(1,d)]
    v,a=min(vals)
    b.append(v);s.append(a)
    m=2**(d.bit_length()-1)
    proposed=m//2 if 2*(d-m)<=m else m
    assert v==(b[proposed]+b[d-proposed])/(1+b[proposed]+b[d-proposed]), (d,a,proposed)
root=Path(__file__).parent
(root/'values.json').write_text(json.dumps([{'d':d,'beta':str(b[d]),'split':s[d]} for d in range(1,N+1)],indent=2)+'\n')
q=lambda x:str(x.numerator)+' / '+str(x.denominator)
source='import Certificate\n\nnamespace Fixed539.Certificate\n\ndef values : Array ℚ := #['+', '.join(q(x) for x in b)+']\n\ndef splits : Array ℕ := #['+', '.join(map(str,s))+']\n\ndef value (d : ℕ) : ℚ := values[d]?.getD 1\ndef split (d : ℕ) : ℕ := splits[d]?.getD 0\n\nset_option maxRecDepth 10000 in\nset_option maxHeartbeats 0 in\ntheorem valid64 : Valid value split 64 := by\n  unfold Valid\n  decide +kernel\n\ntheorem beta_le64 (d : ℕ) (hd : 0 < d) (hn : d ≤ 64) : beta d = (value d : ℝ) :=\n  sound value split 64 valid64 d hd hn\n\n'
for d in [8,9,10,11,12,13,14,15,16,23,24,31,32,47,48,63,64]:
    source+=f'theorem beta_{d} : beta {d} = {q(b[d])} := by\n  convert beta_le64 {d} (by omega) (by omega) using 1; norm_num [value,values]\n\n'
source+='end Fixed539.Certificate\n#print axioms Fixed539.Certificate.valid64\n#print axioms Fixed539.Certificate.beta_le64\n#print axioms Fixed539.Certificate.beta_63\n'
(root/'Values64.lean').write_text(source,encoding='utf8')
for d in [9,10,11,12,13,14,15,23,31,47,63]: print(d,b[d],s[d])


