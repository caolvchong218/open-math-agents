import High14LowerMix
namespace E151Next.Frontier14.Slope
open E151Next.NearFlow (bareCore cross spill rough)
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.Outside.Joint
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z h k a b w v x y : Fin n}

def Clear (U : Finset (Fin n)) : Prop := ∀ x ∈ U, ∀ y ∈ U, ¬Bare G x y

namespace Clear

lemma zero (J : Clear G U) {x : Fin n} (xu : x ∈ U) : NearFlow.bareCore G U x = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro y hy
  exact J x xu y (mem_inter.mp (mem_filter.mp hy).1).2 (mem_filter.mp hy).2

lemma reserve_zero (J : Clear G U) (z : Fin n) : reserve G U z = 0 :=
  sum_eq_zero (fun _ hx => zero G J (mem_inter.mp hx).2)

/-- When a bare label and another label certify the only two paths to
a common neighbour b, it is safe to add b. The two labels are nonadjacent
and neither edge from b is a maximal clique. -/
lemma pair_safe (J : Clear G U) (hz : z ∉ U) {h k b : Fin n}
    (ht : h ∈ N G z ∩ U) (kt : k ∈ N G z ∩ U) (hk : h ≠ k)
    (bare : Bare G z h) (bu : b ∈ U) (hb : G.Adj h b) (kb : G.Adj k b)
    (cap : c G z b ≤ 2) : b ∈ freeSet G z ∧ c G z b = 2 := by
  have bn : b ∉ N G z := fun m => bare.2 b ((memN G).mp m) hb
  have nk := bare.2 k ((memN G).mp (mem_inter.mp kt).1)
  have eq : (N G z).filter (G.Adj b) = {h,k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨(mem_inter.mp ht).1,hb.symm⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp kt).1,kb.symm⟩))) ?_
    simpa [hk,c] using cap
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun w => hz (w ▸ bu),
    fun a => bn ((memN G).mpr a)⟩,?_⟩,by simp [c,eq,hk]⟩
  rintro ⟨q,hq,inc⟩
  obtain ⟨v,vq,nv⟩ := escapes_neighbor G z q hq
  have vb := (mem_insert.mp (inc vq)).resolve_right (fun a => nv ((memN G).mp a))
  subst v
  have pair {y : Fin n} (yq : y ∈ q) (yb : y ≠ b) : y = h ∨ y = k := by
    have a := mem_filter.mpr ⟨(mem_insert.mp (inc yq)).resolve_left yb,hq.1.1 vq yq yb.symm⟩
    simpa only [eq,mem_insert,mem_singleton] using a
  obtain ⟨y,ye⟩ := card_pos.mp (show 0 < (q.erase b).card by
    rw [card_erase_of_mem vq]; have := hq.2; omega)
  obtain ⟨yb,yq⟩ := mem_erase.mp ye
  have yu : y ∈ U := (pair yq yb).elim (fun e => e.symm ▸ (mem_inter.mp ht).2)
    (fun e => e.symm ▸ (mem_inter.mp kt).2)
  obtain ⟨a,aq,ab,ay⟩ := extra_vertex G hq vq yq yb.symm (J b bu y yu)
  have edge := hq.1.1 aq yq ay
  rcases pair aq ab with rfl|rfl <;> rcases pair yq yb with rfl|rfl
  · exact ay rfl
  · exact nk edge
  · exact nk edge.symm
  · exact ay rfl

private lemma forbidden (J : Clear G U) (hz : z ∉ U)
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
  have af := free G aa
  have ae : c G z a = 1 := by unfold c; rw [ax,card_singleton]
  have top := free_sperner G (d := 12) D.fail hd af
  rw [ae] at top
  have fbound : (freeSet G z).card ≤ 2 := by simpa using top
  have ka : ¬ G.Adj k a := by
    intro edge
    have m := mem_filter.mpr ⟨(mem_inter.mp kt).1,edge.symm⟩
    rw [ax,mem_singleton] at m
    exact kh m
  by_cases joint : ∃ b ∈ U, G.Adj h b ∧ G.Adj k b
  · obtain ⟨b,bu,hb,kb⟩ := joint
    have bn : b ∉ N G z := fun m => (out h hh).2 b ((memN G).mp m) hb
    have lo := cap b (mem_sdiff.mpr ⟨bu,bn⟩)
    obtain ⟨bf,be⟩ := pair_safe G J hz hh kt kh.symm (out h hh) bu hb kb lo
    have ab : a ≠ b := by rintro rfl; omega
    have both : (N G z).filter (G.Adj b) = {h,k} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem_filter.mpr ⟨(mem_inter.mp hh).1,hb.symm⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp kt).1,kb.symm⟩))
      simpa [kh.symm,c] using lo
    have cover (x : Fin n) (_ : x ∈ U) (xf : x ∈ freeSet G z) : x = a ∨ x = b := by
      have eq : ({a,b} : Finset (Fin n)) = freeSet G z := by
        refine eq_of_subset_of_card_le (insert_subset af (singleton_subset_iff.mpr bf)) ?_
        simpa [ab] using top
      simpa [← eq] using xf
    have T : Clean.Rules G U z h k a b :=
      ⟨⟨D.fail,hz,fun x hx y hy => J x hx y (mem_inter.mp hy).2,
        hd,pair,kh.symm,out,mem_filter.mpr ⟨am,ax⟩,cover,cap⟩,
        J,bu,ab,bf,hb.symm,kb.symm,both⟩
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

  obtain ⟨b,cover⟩ : ∃ b : Fin n, ∀ x ∈ U, x ∈ freeSet G z → x = a ∨ x = b := by
    have sm : ((freeSet G z).erase a).card ≤ 1 := by rw [card_erase_of_mem af];omega
    rcases ((freeSet G z).erase a).eq_empty_or_nonempty with e|⟨b,bm⟩
    · refine ⟨a,?_⟩
      intro x _ xf
      left
      by_contra xa
      have m := mem_erase.mpr ⟨xa,xf⟩
      rw [e] at m
      exact notMem_empty _ m
    refine ⟨b,?_⟩
    intro x _ xf
    by_cases xa : x = a
    · exact .inl xa
    exact .inr (Finset.card_le_one.mp sm x (mem_erase.mpr ⟨xa,xf⟩) b bm)
  have T : Setup G U z h k a b :=
    ⟨D.fail,hz,fun x hx y hy => J x hx y (mem_inter.mp hy).2,hd,pair,kh.symm,out,
      mem_filter.mpr ⟨am,ax⟩,cover,cap⟩
  have tally := Mix.count T J
  have inc : (N G h ∩ U ∪ N G k ∩ U) ⊆
      (rows G U a b h ∪ rows G U a b k) ∪ {a,b} := by
    intro x hx
    by_cases m : x ∈ ({a,b} : Finset (Fin n))
    · exact mem_union_right _ m
    apply mem_union_left
    exact (mem_union.mp hx).elim (fun e => mem_union_left _ (mem_sdiff.mpr ⟨e,m⟩))
      (fun e => mem_union_right _ (mem_sdiff.mpr ⟨e,m⟩))
  have dis : Disjoint (N G h ∩ U) (N G k ∩ U) := Finset.disjoint_left.mpr
    fun x xh xk => joint ⟨x,(mem_inter.mp xh).2,(memN G).mp (mem_inter.mp xh).1,
      (memN G).mp (mem_inter.mp xk).1⟩
  have bound := (card_le_card inc).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis] at bound
  have := card_union_le (rows G U a b h) (rows G U a b k)
  have := inner_eight G D.core hu
  have := inner_eight G D.core ku
  have cp := card_insert_le a ({b} : Finset (Fin n))
  rw [card_singleton] at cp
  omega

theorem live21 (D : Data G U) (J : Clear G U) (hz : z ∉ U)
    (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 2)
    (p : cross G U z = 0) :
    (active G U z).card ≤ spill G U z := by
  have cap := active_one G D hd
  by_cases pos : 0 < (active G U z).card
  · obtain ⟨a,aa⟩ := card_pos.mp pos
    have ne : spill G U z ≠ 0 := fun e => forbidden G J hz ht p e D hd aa
    by_cases two : (active G U z).card = 2
    · obtain ⟨u,v,uv,pair⟩ := Finset.card_eq_two.mp two
      have um : u ∈ active G U z := by simp [pair]
      have vm : v ∈ active G U z := by simp [pair]
      have rz : rough G U z = 0 := reserve_zero G J z
      have l := zero G J (active_sub G um)
      have r := zero G J (active_sub G vm)
      have f := Pair.paired G D hz hd ht p um vm uv
      omega
    omega
  omega


end Clear
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Clear.live21
