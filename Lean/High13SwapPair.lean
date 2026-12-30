import High13SwapPack
import High13EightRules

namespace E151Next.Swap63

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

/-- Two core points are partners if they share an exterior neighbour. -/
noncomputable def mates (U : Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  U.filter fun v => u ≠ v ∧ ∃ z ∉ U, G.Adj u z ∧ G.Adj v z

lemma mates_rev {u v : Fin n} (hu : u ∈ U) (hv : v ∈ mates G U u) :
    u ∈ mates G U v := by
  obtain ⟨_,ne,z,zo,uz,vz⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hu,ne.symm,z,zo,vz,uz⟩

lemma mates_far (D : Exact G U) (A : AllFlow.Data G U)
    {u v : Fin n} (hu : u ∈ U) (hv : v ∈ mates G U u) :
    ¬ G.Adj u v ∧ ∀ t ∈ U, G.Adj u t → ¬ G.Adj v t := by
  obtain ⟨vu,ne,z,zo,uz,vz⟩ := mem_filter.mp hv
  exact packed G D A z zo u hu v vu uz.symm vz.symm ne

/-- Every exterior row in the price estimate is tight. -/
lemma row_max (D : Exact G U) {u z : Fin n} (hu : u ∈ U) (zy : z ∈ outer G u) :
    c G u z + ((N G u).filter (Bare G z)).card ≤ 4 := by
  by_contra! big
  have strict : 8 < 2 * c G u z + 2 * ((N G u).filter (Bare G z)).card +
      (∑ x ∈ N G u, price G u z x) + (if z ∈ singles G u then 2 else 0) := by omega
  have hd := D.full u hu
  have rows := sum_lt_sum (s := outer G u)
    (fun _ hy => price_row G (d := 12) D.bad hd hy) ⟨z,zy,strict⟩
  have hf : (outer G u).filter (· ∈ singles G u) = singles G u := by
    ext y
    refine mem_filter.trans ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
  simp only [sum_add_distrib,← mul_sum,← sum_filter,hf,sum_const,smul_eq_mul] at rows
  have cols : (∑ y ∈ outer G u, ∑ x ∈ N G u, price G u y x) ≤ 12 * 2 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ N G u, 2 := sum_le_sum fun _ hx => price_column G (d := 12) D.bad hd hx
      _ = 12 * 2 := by simp [hd]
  have eq := (no_slack G D hu).2
  omega


lemma mates_two (D : Exact G U) (A : AllFlow.Data G U) {u v : Fin n}
    (hu : u ∈ U) (hv : v ∈ mates G U u) : c G u v ≤ 2 := by
  obtain ⟨nuv,far⟩ := mates_far G D A hu hv
  have out : v ∈ outer G u := mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hv).2.1.symm,nuv⟩
  have be : (N G u).filter (G.Adj v) ⊆ (N G u).filter (Bare G v) := by
    intro y hy
    obtain ⟨yn,vy⟩ := mem_filter.mp hy
    have uy := (memN G).mp yn
    have yo : y ∉ U := fun h => far y h uy vy
    refine mem_filter.mpr ⟨yn,vy,?_⟩
    exact fun a va ya => exterior G D hu yo uy v a vy.symm ya va
  have low : c G u v ≤ ((N G u).filter (Bare G v)).card := card_le_card be
  have h := row_max G D hu out
  omega

private noncomputable def load (U : Finset (Fin n)) (u v : Fin n) :=
  ((Uᶜ).filter fun z => G.Adj u z ∧ G.Adj v z).card

private lemma exterior_count (D : Exact G U) {u : Fin n} (hu : u ∈ U) :
    ((Uᶜ).filter (G.Adj u)).card = 4 := by
  have eq : (Uᶜ).filter (G.Adj u) = N G u \ (N G u ∩ U) := by
    ext y
    simp [memN]
    tauto
  rw [eq,card_sdiff_of_subset inter_subset_left,internal G D hu,D.eight u hu,D.full u hu]

private lemma load_at (D : Exact G U) (A : AllFlow.Data G U) {u : Fin n} (hu : u ∈ U) :
    (∑ v ∈ U, load G U u v) ≤ 4 + 2 * (mates G U u).card := by
  have point (v : Fin n) (hv : v ∈ U) :
      load G U u v ≤ (if v = u then 4 else 0) + (if v ∈ mates G U u then 2 else 0) := by
    by_cases vu : v = u
    · subst v
      simp [load,exterior_count G D hu]
    rw [if_neg vu,zero_add]
    by_cases mem : v ∈ mates G U u
    · rw [if_pos mem]
      apply le_trans _ (mates_two G D A hu mem)
      apply card_le_card
      intro z hz
      obtain ⟨_,uz,vz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(memN G).mpr uz,vz⟩
    rw [if_neg mem]
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨zo,uz,vz⟩ := mem_filter.mp hz
    exact mem (mem_filter.mpr ⟨hv,Ne.symm vu,z,mem_compl.mp zo,uz,vz⟩)
  have filt : U.filter (· ∈ mates G U u) = mates G U u := by
    ext x
    exact mem_filter.trans ⟨fun p => p.2,fun p => ⟨(mem_filter.mp p).1,p⟩⟩
  have h := sum_le_sum (s := U) point
  rw [sum_add_distrib,← sum_filter,← sum_filter,filt] at h
  have fx : U.filter (· = u) = {u} := by ext x; simp; aesop
  simpa [fx,Nat.mul_comm] using h

/-- Counting ordered pairs of core contacts over each exterior point
gives a lower bound on the total number of partners. -/
theorem mates_many (D : Exact G U) (A : AllFlow.Data G U) :
    5 * U.card ≤ 63 + ∑ u ∈ U, (mates G U u).card := by
  let t (z : Fin n) := (U.filter fun u => G.Adj u z).card
  have ht : (∑ z ∈ Uᶜ, t z) = U.card * 4 := by
    calc
      _ = ∑ u ∈ U, ((Uᶜ).filter (G.Adj u)).card := by
        simp only [t,card_filter]
        rw [sum_comm]
      _ = ∑ _u ∈ U, 4 := sum_congr rfl fun _ hu => exterior_count G D hu
      _ = _ := by simp
  have square (z : Fin n) :
      (∑ u ∈ U, ∑ v ∈ U, if G.Adj u z ∧ G.Adj v z then 1 else 0) = t z * t z := by
    have e (u : Fin n) :
        (∑ v ∈ U, if G.Adj u z ∧ G.Adj v z then 1 else 0) =
          if G.Adj u z then t z else 0 := by
      by_cases h : G.Adj u z <;> simp [h,t]
    simp only [e,← sum_filter,sum_const,smul_eq_mul]
    rfl
  have swap : (∑ u ∈ U, ∑ v ∈ U, load G U u v) = ∑ z ∈ Uᶜ, t z * t z := by
    simp only [load,card_filter]
    conv_lhs => enter [2,u]; rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => square z
  have each (z : Fin n) (_ : z ∈ Uᶜ) : 3 * t z ≤ t z * t z + 2 := by
    by_cases h : 3 ≤ t z
    · exact (Nat.mul_le_mul_right (t z) h).trans (Nat.le_add_right _ _)
    have : t z = 0 ∨ t z = 1 ∨ t z = 2 := by omega
    rcases this with h'|h'|h' <;> rw [h'] <;> decide
  have h := sum_le_sum (s := Uᶜ) each
  rw [← mul_sum,ht,sum_add_distrib,← swap,sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at h
  have hn := D.hn
  have bound := sum_le_sum (s := U) (fun _ hu => load_at G D A hu)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at bound
  have sz := support_small G D A
  omega

end E151Next.Swap63
#print axioms E151Next.Swap63.mates_many

namespace E151Next.Swap63
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} {G E : SimpleGraph (Fin n)} {U : Finset (Fin n)}

structure Pattern (G E : SimpleGraph (Fin n)) (U : Finset (Fin n)) : Prop where
  D : Exact G U
  A : AllFlow.Data G U
  sub : E ≤ G
  dense : 3 * (∑ x, (N E x).card) ≤ ∑ x, linkSum E x
  reg : ∀ u ∈ U, (N E u).card = 8 ∧ N E u = N G u ∩ U
  out : ∀ v ∉ U, N E v = ∅
  rules : EightRules E U

namespace Pattern

noncomputable def ball (E : SimpleGraph (Fin n)) (x : Fin n) := insert x (N E x)

lemma internal_mem (P : Pattern G E U) {a : Fin n} (ha : a ∈ U) : N E a ⊆ U := by
  rw [(P.reg a ha).2]
  exact inter_subset_right

lemma ball_sub (P : Pattern G E U) {a : Fin n} (ha : a ∈ U) : ball E a ⊆ U :=
  insert_subset ha (P.internal_mem ha)

lemma ball_size (P : Pattern G E U) {a : Fin n} (ha : a ∈ U) : (ball E a).card = 9 := by
  have h : a ∉ N E a := fun t => ((memN E).mp t).ne rfl
  rw [ball,card_insert_of_notMem h,(P.reg a ha).1]

lemma noedge (P : Pattern G E U) {a b : Fin n} (ha : a ∈ U) (hb : b ∈ U)
    (ab : a ≠ b) (nad : ¬ E.Adj a b) : c E a b ≤ 4 := by
  have g : ¬ G.Adj a b := by
    intro h
    apply nad
    apply (memN E).mp
    rw [(P.reg a ha).2]
    exact mem_inter.mpr ⟨(memN G).mpr h,hb⟩
  have limit := row_max G P.D ha (mem_filter.mpr ⟨mem_univ b,ab.symm,g⟩)
  have le : c E a b ≤ c G a b := by
    apply card_le_card
    intro x hx
    obtain ⟨xn,bx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(memN G).mpr (P.sub ((memN E).mp xn)),P.sub bx⟩
  omega

lemma separated (P : Pattern G E U) {a b : Fin n} (ha : a ∈ U)
    (hb : b ∈ mates G U a) : Disjoint (ball E a) (ball E b) := by
  obtain ⟨nad,far⟩ := mates_far G P.D P.A ha hb
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases mem_insert.mp hx with rfl|ax
  · rcases mem_insert.mp hy with e|ba
    · exact (mem_filter.mp hb).2.1 e
    exact nad (P.sub ((memN E).mp ba).symm)
  rcases mem_insert.mp hy with rfl|bx
  · exact nad (P.sub ((memN E).mp ax))
  exact far x (P.internal_mem ha ax) (P.sub ((memN E).mp ax)) (P.sub ((memN E).mp bx))

lemma meet (E : SimpleGraph (Fin n)) {a b : Fin n} (ab : a ≠ b) :
    (ball E a ∩ ball E b).card ≤ c E a b + (if E.Adj a b then 2 else 0) := by
  let T := (N E a).filter (E.Adj b)
  by_cases edge : E.Adj a b
  · rw [if_pos edge]
    have le : ball E a ∩ ball E b ⊆ insert a (insert b T) := by
      intro x hx
      obtain ⟨ta,tb⟩ := mem_inter.mp hx
      rcases mem_insert.mp ta with rfl|ax
      · exact mem_insert_self _ _
      rcases mem_insert.mp tb with rfl|bx
      · exact mem_insert_of_mem (mem_insert_self _ _)
      exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨ax,(memN E).mp bx⟩))
    have step := (card_le_card le).trans (card_insert_le _ _)
    have step' := card_insert_le b T
    change (ball E a ∩ ball E b).card ≤ T.card + 2
    omega
  rw [if_neg edge,add_zero]
  apply card_le_card
  intro x hx
  obtain ⟨ta,tb⟩ := mem_inter.mp hx
  rcases mem_insert.mp ta with rfl|ax
  · rcases mem_insert.mp tb with h|ba
    · exact (ab h).elim
    exact (edge ((memN E).mp ba).symm).elim
  rcases mem_insert.mp tb with rfl|bx
  · exact (edge ((memN E).mp ax)).elim
  exact mem_filter.mpr ⟨ax,(memN E).mp bx⟩

lemma large_union (P : Pattern G E U) {a b : Fin n} (ha : a ∈ U) (hb : b ∈ U) (ab : a ≠ b) :
    11 ≤ (ball E a ∪ ball E b).card := by
  have i := meet E ab
  have h := card_union_add_card_inter (ball E a) (ball E b)
  rw [P.ball_size ha,P.ball_size hb] at h
  by_cases edge : E.Adj a b
  · rw [if_pos edge] at i
    have := P.rules.cap a ha b ((memN E).mpr edge)
    omega
  rw [if_neg edge] at i
  have := P.noedge ha hb ab edge
  omega

lemma heavy (P : Pattern G E U) {a b c' : Fin n} (hb : b ∈ U)
    (ba : a ∈ mates G U b) (bc : c' ∈ mates G U b) (ac : a ≠ c') :
    c' ∈ N E a ∧ 25 ≤ U.card + c E a c' ∧ 4 ≤ c E a c' := by
  have ha := (mem_filter.mp ba).1
  have hc := (mem_filter.mp bc).1
  have inc : ball E b ∪ (ball E a ∪ ball E c') ⊆ U :=
    union_subset (P.ball_sub hb) (union_subset (P.ball_sub ha) (P.ball_sub hc))
  have small := card_le_card inc
  have d : Disjoint (ball E b) (ball E a ∪ ball E c') :=
    disjoint_union_right.mpr ⟨P.separated hb ba,P.separated hb bc⟩
  rw [card_union_of_disjoint d,P.ball_size hb] at small
  have h := card_union_add_card_inter (ball E a) (ball E c')
  rw [P.ball_size ha,P.ball_size hc] at h
  have m := meet E ac
  have lim := support_small G P.D P.A
  by_cases edge : E.Adj a c'
  · rw [if_pos edge] at m
    exact ⟨(memN E).mpr edge,by omega,by omega⟩
  rw [if_neg edge] at m
  have := P.noedge ha hc ac edge
  omega

lemma mate_limit (P : Pattern G E U) {a : Fin n} (ha : a ∈ U) :
    (mates G U a).card ≤ 2 := by
  by_contra! h
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (mates G U a).card by omega)
  have h' : 1 < ((mates G U a).erase b).card := by rw [card_erase_of_mem hb]; omega
  obtain ⟨x,y,hx,hy,xy⟩ := one_lt_card_iff.mp h'
  obtain ⟨xb,mx⟩ := mem_erase.mp hx
  obtain ⟨yb,my⟩ := mem_erase.mp hy
  obtain ⟨bx,_,cx⟩ := P.heavy ha hb mx xb.symm
  obtain ⟨by',_,cy⟩ := P.heavy ha hb my yb.symm
  exact P.rules.apart b (mem_filter.mp hb).1 x bx y by' cx cy
    ((memN E).mp (P.heavy ha mx my xy).1)

lemma no_square (P : Pattern G E U) {a b r s : Fin n} (ha : a ∈ U) (hb : b ∈ U)
    (ab : a ≠ b) (rs : r ≠ s)
    (ar : r ∈ mates G U a) (as' : s ∈ mates G U a)
    (br : r ∈ mates G U b) (bs : s ∈ mates G U b) : False := by
  have hr := (mem_filter.mp ar).1
  have hs := (mem_filter.mp as').1
  have d : Disjoint (ball E a ∪ ball E b) (ball E r ∪ ball E s) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨P.separated ha ar,P.separated ha as'⟩,
       disjoint_union_right.mpr ⟨P.separated hb br,P.separated hb bs⟩⟩
  have h := card_le_card (union_subset (union_subset (P.ball_sub ha) (P.ball_sub hb))
    (union_subset (P.ball_sub hr) (P.ball_sub hs)))
  rw [card_union_of_disjoint d] at h
  have h1 := P.large_union ha hb ab
  have h2 := P.large_union hr hs rs
  have lim := support_small G P.D P.A
  omega

end Pattern
end E151Next.Swap63
#print axioms E151Next.Swap63.Pattern.no_square
