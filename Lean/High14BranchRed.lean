import High14BranchDoubled
namespace E151Next.Frontier14.Slope.Doubled
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow (bare_gap bareCore cross spill gap gap_card)
open E151Next.NearFlow.Press22 (spokes spokes_link spokes_ind)
open E151Next.Outside E151Next.Outside.Labels E151Next.Outside.Counting
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z a b h k w v x y t : Fin n}

noncomputable def outside (U : Finset (Fin n)) := (Uᶜ).filter fun z => (N G z ∩ U).card = 2
noncomputable def red (U : Finset (Fin n)) := U.filter fun u => bareCore G U u = 1
noncomputable def sent (U : Finset (Fin n)) (a : Fin n) :=
  (outside G U).filter fun z => a ∈ received G U z
noncomputable def senders (U : Finset (Fin n)) (h : Fin n) :=
  (red G U).filter fun a => h ∈ links G U a

structure Final (U : Finset (Fin n)) : Prop where
  D : Data G U
  cap : ∀ u ∈ U, bareCore G U u ≤ 1
  full : ∀ u ∈ U, (N G u).card = 13
  lk : ∀ u ∈ U, (links G U u).card = 8
  t40 : (outside G U).card = 40
  s10 : (red G U).card = 10
  two : ∀ z ∉ U, (N G z ∩ U).card = 2 → (N G z).card = 12 ∧ (received G U z).card = 2 ∧
    cross G U z = 0 ∧ spill G U z = 0

namespace Final
variable {G} (T : Final G U)
include T

lemma basic (zo : z ∈ outside G U) : (N G z).card = 12 ∧ (received G U z).card = 2 ∧
    cross G U z = 0 ∧ spill G U z = 0 :=
  T.two z (mem_compl.mp (mem_filter.mp zo).1) (mem_filter.mp zo).2

lemma unique (zo : z ∈ outside G U) (aa : a ∈ active G U z) (bb : b ∈ active G U z)
    (ax : (N G z).filter (G.Adj a) = {h}) (bx : (N G z).filter (G.Adj b) = {h}) : a = b := by
  by_contra ne
  obtain ⟨hd,_,p,e⟩ := T.basic zo
  have := Pair.same_bound G T.D (mem_compl.mp (mem_filter.mp zo).1) hd
    (mem_filter.mp zo).2 p aa bb ne ax bx
  have := T.cap a (active_sub G aa)
  have := T.cap b (active_sub G bb)
  omega

lemma source_red (zo : z ∈ outside G U) (ar : a ∈ received G U z) : a ∈ red G U := by
  obtain ⟨hd,sz,p,e⟩ := T.basic zo
  obtain ⟨b,br⟩ := card_pos.mp (show 0 < ((received G U z).erase a).card by
    rw [card_erase_of_mem ar,sz]; decide)
  obtain ⟨ba,br⟩ := mem_erase.mp br
  have aa := received_sub G U z ar
  have bb := received_sub G U z br
  have au := active_sub G aa
  have bu := active_sub G bb
  have alt := HardPair.block G T.D (mem_compl.mp (mem_filter.mp zo).1) hd
    (mem_filter.mp zo).2 p aa bb ba.symm
  have ca := T.cap a au
  have cb := T.cap b bu
  have ab := alt.resolve_right (by omega)
  have pos : 0 < bareCore G U a :=
    card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr ab.1,bu⟩,ab⟩⟩
  exact mem_filter.mpr ⟨au,by omega⟩

lemma some_red (zo : z ∈ outside G U) : 1 ≤ (N G z ∩ red G U).card := by
  obtain ⟨hd,sz,p,e⟩ := T.basic zo
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp sz
  have aa := received_sub G U z (show a ∈ received G U z by simp [eq])
  have bb := received_sub G U z (show b ∈ received G U z by simp [eq])
  obtain ⟨_,h,hn,_,ax⟩ := active_in G aa
  obtain ⟨_,k,kn,_,bx⟩ := active_in G bb
  have rel := force G T.D (mem_compl.mp (mem_filter.mp zo).1) hd
    (mem_filter.mp zo).2 p e aa bb ab ax bx T.cap
  have hc := T.cap h (mem_inter.mp hn).2
  have kc := T.cap k (mem_inter.mp kn).2
  apply card_pos.mpr
  by_cases hh : bareCore G U h = 1
  · exact ⟨h,mem_inter.mpr ⟨(mem_inter.mp hn).1,mem_filter.mpr ⟨(mem_inter.mp hn).2,hh⟩⟩⟩
  exact ⟨k,mem_inter.mpr ⟨(mem_inter.mp kn).1,mem_filter.mpr ⟨(mem_inter.mp kn).2,by omega⟩⟩⟩

lemma four (hr : h ∈ red G U) : (N G h ∩ outside G U).card ≤ 4 := by
  obtain ⟨hu,hb⟩ := mem_filter.mp hr
  have hd := T.full h hu
  have hl := T.lk h hu
  have hg := bare_gap G U h
  have gc := gap_card G U h
  have su := split_degree G U h
  have inc : N G h ∩ outside G U ⊆ N G h ∩ Uᶜ :=
    inter_subset_inter (Subset.refl _) (filter_subset _ _)
  exact (card_le_card inc).trans (by omega)

lemma one_red (zo : z ∈ outside G U) : (N G z ∩ red G U).card = 1 := by
  let Z := outside G U
  let R := red G U
  have turn : (∑ z ∈ Z, (N G z ∩ R).card) = ∑ a ∈ R, (N G a ∩ Z).card := by
    have eq (u : Fin n) (A : Finset (Fin n)) : N G u ∩ A = A.filter (G.Adj u) := by
      ext w
      simp [memN,and_comm]
    simp only [eq,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [G.adj_comm]
  have up := sum_le_sum (s := R) (f := fun a => (N G a ∩ Z).card) (g := fun _ => (4 : ℕ))
    (fun _ e => T.four e)
  rw [sum_const,smul_eq_mul] at up
  by_contra no
  have lo : (∑ _z ∈ Z, (1 : ℕ)) < ∑ z ∈ Z, (N G z ∩ R).card :=
    sum_lt_sum (fun _ e => T.some_red e) ⟨z,zo,lt_of_le_of_ne (T.some_red zo) (Ne.symm no)⟩
  rw [sum_const,smul_eq_mul,turn] at lo
  have r : R.card = 10 := T.s10
  have t : Z.card = 40 := T.t40
  omega

end Final
end E151Next.Frontier14.Slope.Doubled
#print axioms E151Next.Frontier14.Slope.Doubled.Final.one_red
