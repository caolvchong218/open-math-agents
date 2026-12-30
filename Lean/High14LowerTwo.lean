import High14LowerClean
import High14Upper74Defs

namespace E151Next.Frontier14.Slope.Clean
open E151Next.NearFlow (bareCore cross spill rough)
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.Outside.JointColumns (block_safe)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z h k a b w v x y : Fin n}

def tag (a b h k x t : Fin n) : Prop :=
  (t = h ∨ t = k) ∧ G.Adj t x ∧
  (t = h → G.Adj a x ∧ ∀ u, G.Adj u a → G.Adj u h → ¬ G.Adj u x) ∧
  (t = k → G.Adj b x ∧ ∀ u, G.Adj u b → G.Adj u k → ¬ G.Adj u x)

lemma tags_differ {r s : Fin n} (tx : tag G a b h k x r) (ty : tag G a b h k y s)
    (xy : G.Adj x y) : r ≠ s := by
  rintro rfl
  rcases tx.1 with eq|eq
  · exact (tx.2.2.1 eq).2 y (ty.2.2.1 eq).1.symm (eq ▸ ty.2.1.symm) xy.symm
  exact (tx.2.2.2 eq).2 y (ty.2.2.2 eq).1.symm (eq ▸ ty.2.1.symm) xy.symm

namespace Rules
variable {G} (T : Rules G U z h k a b)
include T

lemma tagged (hw : w ∈ N G z \ U) (sz : (pile G U a b h k w).card = 2)
    (px : x ∈ pile G U a b h k w) :
    ∃ t, tag G a b h k x t ∧ ∀ u ∈ (N G z).erase w, G.Adj x u → u = t := by
  obtain ⟨i,ih,ai,ph⟩ := T.gain_h hw sz
  obtain ⟨j,jk,bj,pk⟩ := T.gain_k hw sz ih ph
  have ne : i ≠ j := fun e => Finset.disjoint_left.mp (T.disjoint_cols hw) ih (e.symm ▸ jk)
  have pair : ({i,j} : Finset (Fin n)) = pile G U a b h k w :=
    eq_of_subset_of_card_le (insert_subset (mem_union_left _ ih)
      (singleton_subset_iff.mpr (mem_union_right _ jk))) (by rw [sz,card_pair ne])
  rw [← pair,mem_insert,mem_singleton] at px
  rcases px with rfl|rfl
  · exact ⟨h,⟨Or.inl rfl,(memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp ih).1).1).1,
      fun _ => ⟨ai,ph⟩,fun e => (T.hk e).elim⟩,(T.col_fact T.hmem hw ih).2.2⟩
  exact ⟨k,⟨Or.inr rfl,(memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp jk).1).1).1,
    fun e => (T.hk e.symm).elim,fun _ => ⟨bj,pk⟩⟩,(T.col_fact T.kmem hw jk).2.2⟩

/-- Dropping two duplicated columns frees four rows. Their two
possible labels would have to differ on each edge of a triangle. -/
lemma single_double (hw : w ∈ N G z \ U) (hv : v ∈ N G z \ U)
    (sw : (pile G U a b h k w).card = 2) (sv : (pile G U a b h k v).card = 2) :
    w = v := by
  by_contra ne
  let P := pile G U a b h k w ∪ pile G U a b h k v
  let R := ((N G z).erase w).erase v
  have rs : R ⊆ N G z := (erase_subset _ _).trans (erase_subset _ _)
  have dis : Disjoint (pile G U a b h k w) (pile G U a b h k v) := by
    apply Finset.disjoint_left.mpr
    intro u uw uv
    exact (mem_sdiff.mp hv).2 ((T.combined hw uw).2.2 v
      (mem_erase.mpr ⟨Ne.symm ne,(mem_sdiff.mp hv).1⟩) (T.combined hv uv).2.1.1)
  have info (u : Fin n) (up : u ∈ P) : u ∈ U \ N G z :=
    (mem_union.mp up).elim (fun e => (T.combined hw e).1) (fun e => (T.combined hv e).1)
  have one (u : Fin n) (up : u ∈ P) :
      ∃ t, tag G a b h k u t ∧ ∀ i ∈ R, G.Adj u i → i = t := by
    rcases mem_union.mp up with uw|uv
    · obtain ⟨t,tag',own⟩ := T.tagged hw sw uw
      exact ⟨t,tag',fun _ m => own _ (mem_of_mem_erase m)⟩
    obtain ⟨t,tag',own⟩ := T.tagged hv sv uv
    exact ⟨t,tag',fun _ m => own _ (mem_erase.mpr ⟨(mem_erase.mp m).1,rs m⟩)⟩
  have apart : Disjoint P R :=
    Finset.disjoint_left.mpr fun u up ur => (mem_sdiff.mp (info u up)).2 (rs ur)
  have big : 14 ≤ (P ∪ R).card := by
    rw [card_union_of_disjoint apart]
    unfold P R
    rw [card_union_of_disjoint dis,sw,sv,card_erase_of_mem
      (mem_erase.mpr ⟨Ne.symm ne,(mem_sdiff.mp hv).1⟩),card_erase_of_mem (mem_sdiff.mp hw).1,T.hd]
  obtain ⟨q,hq,inc⟩ := large_set G (d := 13) T.bad _ big
  obtain ⟨i,iq,ni⟩ := escapes_neighbor G z q hq
  have ip := (mem_union.mp (inc iq)).resolve_right fun ir => ni ((memN G).mp (rs ir))
  obtain ⟨l,il,io⟩ := one i ip
  have iu := (mem_sdiff.mp (info i ip)).1
  have lu : l ∈ U := (mem_inter.mp (show l ∈ N G z ∩ U by
    rw [T.pair,mem_insert,mem_singleton]; exact il.1)).2
  have part {j : Fin n} (jq : j ∈ q) (ji : j ≠ i) : j ∈ P ∨ j = l :=
    (mem_union.mp (inc jq)).imp_right fun jr => io _ jr (hq.1.1 iq jq ji.symm)
  have core {j : Fin n} (jq : j ∈ q) (ji : j ≠ i) : j ∈ U :=
    (part jq ji).elim (fun jp => (mem_sdiff.mp (info j jp)).1) (fun e => e.symm ▸ lu)
  obtain ⟨j,je⟩ := card_pos.mp (show 0 < (q.erase i).card by
    rw [card_erase_of_mem iq];have := hq.2;omega)
  obtain ⟨ji,jq⟩ := mem_erase.mp je
  obtain ⟨p,pq,pi,pj⟩ := extra_vertex G hq iq jq ji.symm (T.clean _ iu _ (core jq ji))
  have ij := hq.1.1 iq jq ji.symm
  have ip' := hq.1.1 iq pq pi.symm
  have jp' := hq.1.1 jq pq pj.symm
  have miss {c d : Fin n} (cp : c ∈ P) (dr : d ∈ R) (ic : G.Adj i c)
      (id' : G.Adj i d) (cd : G.Adj c d) : False := by
    obtain ⟨r,rc,co⟩ := one c cp
    exact tags_differ G il rc ic ((io d dr id').symm.trans (co d dr cd))
  rcases mem_union.mp (inc jq) with jP|jR <;> rcases mem_union.mp (inc pq) with pP|pR
  · obtain ⟨r,jr,_⟩ := one j jP
    obtain ⟨s,ps,_⟩ := one p pP
    have lr := tags_differ G il jr ij
    have ls := tags_differ G il ps ip'
    have rr := tags_differ G jr ps jp'
    have li := il.1
    have ri := jr.1
    have si := ps.1
    omega
  · exact miss jP pR ij ip' jp'
  · exact miss pP jR ip' ij jp'.symm
  exact pj ((io _ pR ip').trans (io _ jR ij).symm)

lemma bound :
    (rows G U a b h).card + (rows G U a b k).card ≤ 11 := by
  let F := fun u => (pile G U a b h k u).card
  let L := N G z \ U
  have cap : (L.filter (fun w => F w = 2)).card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw v hv
    exact T.single_double (mem_filter.mp hw).1 (mem_filter.mp hv).1
      (mem_filter.mp hw).2 (mem_filter.mp hv).2
  have each (w : Fin n) (hw : w ∈ L) :
      (col G U a b h w).card + (col G U a b k w).card ≤ 1 + (if F w = 2 then 1 else 0) := by
    have e : F w = (col G U a b h w).card + (col G U a b k w).card :=
      card_union_of_disjoint (T.disjoint_cols hw)
    have le : F w ≤ 2 := T.size_column hw
    split <;> omega
  have sum := sum_le_sum (s := L) each
  rw [sum_add_distrib,sum_add_distrib,← card_filter,sum_const,smul_eq_mul] at sum
  have sz : L.card = 10 := by
    unfold L
    rw [card_sdiff,T.hd,inter_comm U,T.pair];simp [T.hk]
  have left := T.row_bound T.hmem
  have right := T.row_bound T.kmem
  unfold L at sum sz cap
  omega

end Rules
end E151Next.Frontier14.Slope.Clean
#print axioms E151Next.Frontier14.Slope.Clean.Rules.bound

namespace E151Next.Frontier14.Slope.Clean
open E151Next.NearFlow (bareCore cross spill rough)
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.Outside.JointColumns (block_safe)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z h k a b w v x y : Fin n}

private lemma clean_for (J : Joined G U) (hz : z ∉ U)
    (ht : (N G z ∩ U).card = 2) (p : cross G U z = 0) (e : spill G U z = 0)
    (D : Data G U) (hd : (N G z).card = 12) (aa : a ∈ active G U z) : False := by
  obtain ⟨am,h,hh,hl,ax⟩ := active_in G aa
  obtain ⟨k,ke⟩ := card_pos.mp (show 0 < ((N G z ∩ U).erase h).card by
    rw [card_erase_of_mem hh,ht]; decide)
  obtain ⟨kh,kt⟩ := mem_erase.mp ke
  have pair : N G z ∩ U = {h,k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr kt)) ?_
    simp [kh.symm,ht]
  have out (v : Fin n) (hv : v ∈ N G z ∩ U) : Bare G z v := by
    by_contra no
    have pos : 0 < cross G U z := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,no⟩⟩
    omega
  have cap (x : Fin n) (hx : x ∈ U \ N G z) : c G z x ≤ 2 := by
    have le : c G x z - 2 ≤ spill G U z := single_le_sum (f := fun u => c G u z - 2)
      (fun _ _ => Nat.zero_le _) hx
    rw [cc G x z] at le
    omega
  have hu := (mem_inter.mp hh).2
  have ku := (mem_inter.mp kt).2
  obtain ⟨b,bu,hb,kb⟩ := J h hu k ku kh.symm
  have bn : b ∉ N G z := fun m => (out h hh).2 b ((memN G).mp m) hb
  have lo := cap b (mem_sdiff.mpr ⟨bu,bn⟩)
  obtain ⟨bf,be⟩ := pair_free G J hz hh kt kh.symm (out h hh) bu hb kb lo
  have ae : c G z a = 1 := by unfold c;rw [ax,card_singleton]
  have ab : a ≠ b := by rintro rfl; omega
  have ka : ¬ G.Adj k a := by
    intro edge
    have m := mem_filter.mpr ⟨(mem_inter.mp kt).1,edge.symm⟩
    rw [ax,mem_singleton] at m
    exact kh m
  have both : (N G z).filter (G.Adj b) = {h,k} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_filter.mpr ⟨(mem_inter.mp hh).1,hb.symm⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp kt).1,kb.symm⟩))
    simpa [kh.symm,c] using lo
  have af := free G aa
  have cover (x : Fin n) (_ : x ∈ U) (xf : x ∈ freeSet G z) : x = a ∨ x = b := by
    have bound := free_sperner G (d := 12) D.fail hd af
    rw [ae] at bound
    have eq : ({a,b} : Finset (Fin n)) = freeSet G z := by
      refine eq_of_subset_of_card_le (insert_subset af (singleton_subset_iff.mpr bf)) ?_
      simpa [ab] using bound
    simpa [← eq] using xf
  have T : Rules G U z h k a b :=
    ⟨⟨D.fail,hz,fun x hx y hy => joined_clear G J x hx y (mem_inter.mp hy).2,
      hd,pair,kh.symm,out,mem_filter.mpr ⟨am,ax⟩,cover,cap⟩,
      joined_clear G J,bu,ab,bf,hb.symm,kb.symm,both⟩
  have left : 6 ≤ (rows G U a b h).card := by
    have dom := inner_eight G D.core hu
    have inc := card_le_card (show (N G h ∩ U) ∩ {a,b} ⊆ ({a,b} : Finset (Fin n)) from inter_subset_right)
    have part := card_sdiff_add_card_inter (N G h ∩ U) {a,b}
    rw [card_pair ab] at inc
    unfold rows
    omega
  have right : 7 ≤ (rows G U a b k).card := by
    have dom := inner_eight G D.core ku
    have inc : (N G k ∩ U) ∩ {a,b} ⊆ ({b} : Finset (Fin n)) := by
      intro x hx
      obtain ⟨xn,xp⟩ := mem_inter.mp hx
      exact (mem_insert.mp xp).resolve_left
        (fun xa => ka (xa ▸ (memN G).mp (mem_inter.mp xn).1))
    have le := card_le_card inc
    rw [card_singleton] at le
    have part := card_sdiff_add_card_inter (N G k ∩ U) {a,b}
    unfold rows
    omega
  have := T.bound
  omega

theorem live (D : Data G U) (J : Joined G U) (hz : z ∉ U)
    (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 2)
    (p : cross G U z = 0) :
    (active G U z).card ≤ spill G U z := by
  have cap := active_one G D hd
  by_cases pos : 0 < (active G U z).card
  · obtain ⟨a,aa⟩ := card_pos.mp pos
    have ne : spill G U z ≠ 0 := fun e => clean_for G J hz ht p e D hd aa
    by_cases two : (active G U z).card = 2
    · obtain ⟨u,v,uv,pair⟩ := Finset.card_eq_two.mp two
      have um : u ∈ active G U z := by simp [pair]
      have vm : v ∈ active G U z := by simp [pair]
      have zero : rough G U z = 0 := joined_reserve G J z
      have l := joined_zero G J (active_sub G um)
      have r := joined_zero G J (active_sub G vm)
      have f := Pair.paired G D hz hd ht p um vm uv
      omega
    omega
  omega

theorem pair74 (D : Data G U) (J : Joined G U) (hz : z ∉ U)
    (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 2) :
    12*(received G U z).card ≤ extra74 G U z := by
  have cap := active_one G D hd
  have le := card_le_card (received_sub G U z)
  have charge := live G D J hz hd ht
  unfold extra74
  by_cases p : cross G U z = 0
  · specialize charge p
    omega
  omega

end E151Next.Frontier14.Slope.Clean
#print axioms E151Next.Frontier14.Slope.Clean.pair74
