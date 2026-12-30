import High14Upper74WideCol
import High14Upper74WidePay
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint E151Next.Outside.Counting
namespace Wide
open E151Next.NearFlow.Press22
variable {a h k z : Fin n}

open E151Next.Outside.Labels
open E151Next.Frontier14.Slope.Patch (duty)
private lemma contactsJoined (U : Finset (Fin n)) (z : Fin n) : cross G U z ≤ contacts G U z := by
  let B := (N G z ∩ U).filter (fun x => ¬ Bare G z x)
  have bound (x : Fin n) (hx : x ∈ B) : 1 ≤ c G x z := by
    obtain ⟨xu,no⟩ := mem_filter.mp hx
    have zx := (memN G).mp (mem_inter.mp xu).1
    by_contra! e
    apply no
    refine ⟨zx,?_⟩
    intro y zy xy
    exact Nat.not_le_of_lt e (card_pos.mpr ⟨y,mem_filter.mpr ⟨(memN G).mpr xy,zy⟩⟩)
  have le := sum_le_sum (s := B) (f := fun _ => (1:ℕ)) bound
  rw [sum_const,smul_eq_mul,mul_one] at le
  exact le.trans (sum_le_sum_of_subset (filter_subset _ _))




set_option maxHeartbeats 850000 in
private lemma ratio {d t s e m p b r f : ℕ}
    (hi : d ≤ 13) (raw : s ≤ (14-d)*t) (walk : 10*t+s ≤ e+m+46) (mix : p ≤ m)
    (small : 2 ≤ t → 3*b+3*r ≤ f ∧ 7*r ≤ f+4*t)
    (full : d=13 → s=0 ∧ 9*t ≤ 13+9*p+e+r)
    (near : d=12 → s ≤ 2 ∧ (2 ≤ t →
      18*t+2*s ≤ 52+16*p+3*e ∧ (0<s → 9*t+s ≤ 25+8*p+e) ∧
      (t=3 → p=0 → e=1 → s=0 → 3 ≤ f) ∧
      (t=2 → p=0 → s=2 → (e=0 → 11 ≤ f) ∧ (e=1 → 6 ≤ f))))
    (one : d=12 → t=2 → p=0 → s=1 → e=0 → 6 ≤ f)
    (two : d=11 → 2*s ≤ 8+b ∧ (p=0 → 3*s ≤ 12+b) ∧
      (p=0 → e=0 → b=0 → r=0 → s ≤ 3))
    (three : d=10 → (t=2 ∨ t=3) → 2*s ≤ 2*(2*t+2)+b)
    (four : d=9 → t=3 → p=0 → s ≤ 13 + 2*e + 2*m) :
    47*s + 168*t ≤ 184 + 79*((13-d)*t) + 47*e + 47*m + 112*p + 15*Q t + 8*f := by
  by_cases big : 7 ≤ t
  · clear full near one two three four small
    omega
  by_cases sm : t ≤ 1
  · clear near one two three four small
    by_cases z : t=0
    · rw [z] at raw ⊢
      omega
    rw [show t=1 by omega] at raw ⊢
    by_cases y : d=13
    · have := full y
      omega
    omega
  have q2 : t=2 → Q t=0 := by rintro rfl; decide
  have q3 : t=3 → Q t=2 := by rintro rfl; decide
  have q4 : t=4 → Q t=6 := by rintro rfl; decide
  have q5 : t=5 → Q t=12 := by rintro rfl; decide
  have q6 : t=6 → Q t=20 := by rintro rfl; decide
  have cost := small (by omega)
  by_cases six : t=6
  · have := q6 six
    clear full near one two three four small q2 q3 q4 q5 q6
    omega
  by_cases bot : d ≤ 8
  · clear full near one two three four small cost q2 q3 q4 q5 q6
    have mul := Nat.mul_le_mul_right t (show 5 ≤ 13-d by omega)
    rw [show 14-d = 13-d + 1 by omega,Nat.add_mul,one_mul] at raw
    by_cases t4 : 4 ≤ t <;> omega
  rcases (show d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 by omega) with hd|hd|hd|hd|hd
  · clear full near one two three small q2 q4 q5 q6
    specialize four hd
    rw [hd] at raw ⊢
    by_cases t3 : t=3
    · have := q3 t3
      by_cases z : p=0
      · have := four t3 z
        omega
      omega
    by_cases t2 : t=2 <;> omega
  · clear full near one two four small q2 q4 q5 q6
    specialize three hd
    rw [hd] at raw ⊢
    by_cases mid : t=2 ∨ t=3
    · have := three mid
      rcases mid with h|h
      · omega
      have := q3 h
      omega
    omega
  · clear full near one three four small q2 q6
    obtain ⟨le,free,thin⟩ := two hd
    rw [hd] at raw ⊢
    by_cases five : t=5
    · have := q5 five
      omega
    by_cases four : t=4
    · have := q4 four
      by_cases p0 : p=0
      · have := free p0
        omega
      omega
    by_cases p0 : p=0
    · have := free p0
      by_cases clean : e=0 ∧ b=0 ∧ r=0
      · have := thin p0 clean.1 clean.2.1 clean.2.2
        by_cases three : t=3
        · have := q3 three
          omega
        omega
      by_cases three : t=3
      · have := q3 three
        omega
      omega
    omega
  · clear full two three four small q2 q6
    obtain ⟨cap,nr⟩ := near hd
    obtain ⟨le,live,tight,high⟩ := nr (by omega)
    specialize one hd
    rw [hd]
    by_cases five : t=5
    · have := q5 five
      omega
    by_cases four : t=4
    · have := q4 four
      omega
    by_cases three : t=3
    · have := q3 three
      by_cases pos : 0<s
      · have := live pos
        omega
      by_cases x : p=0 ∧ e=1
      · have := tight three x.1 x.2 (by omega)
        omega
      omega
    by_cases p0 : p=0
    · by_cases s2 : s=2
      · obtain ⟨a,c⟩ := high (by omega) p0 s2
        by_cases z : e=0
        · have := a z
          omega
        by_cases o : e=1
        · have := c o
          omega
        omega
      by_cases rest : s=1 ∧ e=0
      · have := one (by omega) p0 rest.1 rest.2
        omega
      omega
    omega
  clear near one two three four small q2 q6
  obtain ⟨z,pr⟩ := full hd
  rw [hd]
  by_cases five : t=5
  · have := q5 five
    by_cases large : 4 ≤ p <;> omega
  by_cases four : t=4
  · have := q4 four
    by_cases large : 3 ≤ p <;> omega
  by_cases three : t=3
  · have := q3 three
    by_cases large : 2 ≤ p <;> omega
  by_cases large : 1 ≤ p <;> omega


lemma column (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card = 23) (hz : z ∉ U)
    (single : (N G z).card = 12 → (N G z ∩ U).card = 2 → cross G U z = 0 →
      (active G U z).card = 1 → spill G U z = 0 → 6 ≤ cost G U z) :
    47*(active G U z).card + 168*(N G z ∩ U).card ≤
      184 + 79*((13-(N G z).card)*(N G z ∩ U).card) + 47*spill G U z +
        47*contacts G U z + 112*cross G U z + 15*Q (N G z ∩ U).card + 8*cost G U z := by
  have inc : active G U z ⊆ pool G U U z := by
    intro x hx
    obtain ⟨m,h,hh,_,sl⟩ := Slope.active_in G hx
    exact mem_biUnion.mpr ⟨h,hh,mem_filter.mpr ⟨m,sl⟩⟩
  have walk : 10*(N G z ∩ U).card + (active G U z).card ≤
      spill G U z + contacts G U z + 46 := by
    have h := Outside.Next.walk_strength G D.diam D.core hz
    have le : (active G U z).card ≤ singlesAt G U U z :=
      (card_le_card inc).trans_eq (pool_card G U U z)
    unfold spill
    unfold over at h
    omega
  refine ratio (b := duty G U z) (r := rough G U z) (Nat.le_of_lt_succ (D.degree z))
    (active_cap G D z) walk (contactsJoined G U z) ?_ ?_ ?_ single ?_
    (Patch.ten G D hz) ?_
  · intro ht
    have q := tag_cost G D hn hm ht
    exact ⟨q.1,q.2.1⟩
  · intro hd
    have q := Every.full_base G D hz hd
    exact ⟨active_empty G D hd,by omega⟩
  · intro hd
    exact ⟨active_one G D hd,twelve_base G D W hn hm hz hd⟩
  · intro hd
    exact ⟨Patch.eleven G D hz hd,eleven_strict G D hz hd,Patch.thin G D hz hd⟩
  · intro hd ht p
    have q := Every.pressure G D z
    rw [hd,ht,free_cross G p] at q
    omega

set_option maxHeartbeats 1600000 in
theorem critical (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card = 23)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    ∃ z ∉ U, (N G z).card = 12 ∧ (N G z ∩ U).card = 2 ∧ cross G U z = 0 ∧
      (active G U z).card = 1 ∧ spill G U z = 0 ∧ duty G U z + rough G U z ≤ 1 := by
  by_contra! none
  have all (z : Fin n) (hz : z ∈ Uᶜ) := column G D W hn hm (mem_compl.mp hz) (by
    intro hd ht p s e
    have v := none z (mem_compl.mp hz) hd ht p s e
    have w := (tag_cost G D hn hm (show 2 ≤ (N G z ∩ U).card by omega)).1
    omega)
  have income := budget G D hn hm lower point
  have walk := walk14 G D
  have cut := cut_short14 G D
  have size : (Uᶜ).card + U.card = 74 := by simp [hn]
  have loss := Patch.shadow_fine G D
  have inc := sum_le_sum (s := Uᶜ) (fun z _ => card_le_card (received_sub G U z))
  have cols := sum_le_sum all
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at cols income
  rw [hm] at walk
  omega

end Wide
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Wide.critical
