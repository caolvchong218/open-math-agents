import High14LowerSixLayer

namespace E151Next.Frontier14.Six
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {A B C : Finset (Fin n)} {x y z h : Fin n}

lemma disjoint_pairs (f : Fin n → Finset (Fin n)) (sb : B.card = 4) (sc : C.card = 4)
    (sub : ∀ y ∈ B, f y ⊆ C) (sz : ∀ y ∈ B, (f y).card = 2)
    (inj : Set.InjOn f (↑B : Set (Fin n))) :
    ∃ y ∈ B, ∃ z ∈ B, y ≠ z ∧ Disjoint (f y) (f z) ∧ f y ∪ f z = C := by
  let g := fun y => C \ f y
  have ge (y : Fin n) (hy : y ∈ B) : (g y).card = 2 := by
    unfold g
    rw [card_sdiff_of_subset (sub y hy),sz y hy,sc]
  have gj : Set.InjOn g (↑B : Set (Fin n)) := by
    intro a ha b hb eq
    apply inj ha hb
    calc
      f a = C \ g a := (Finset.sdiff_sdiff_eq_self (sub a ha)).symm
      _ = C \ g b := by rw [eq]
      _ = f b := Finset.sdiff_sdiff_eq_self (sub b hb)
  have main : ¬ Disjoint (B.image f) (B.image g) := by
    intro dis
    have inc : B.image f ∪ B.image g ⊆ C.powersetCard 2 := by
      intro s hs
      rcases mem_union.mp hs with a|b
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp a
        exact mem_powersetCard.mpr ⟨sub y hy,sz y hy⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp b
      exact mem_powersetCard.mpr ⟨sdiff_subset,ge y hy⟩
    have h := card_le_card inc
    rw [card_union_of_disjoint dis,card_image_of_injOn inj,card_image_of_injOn gj,
      card_powersetCard,sc,sb] at h
    norm_num [Nat.choose] at h
  obtain ⟨s,a,b⟩ := not_disjoint_iff.mp main
  obtain ⟨y,hy,rfl⟩ := mem_image.mp a
  obtain ⟨z,hz,e⟩ := mem_image.mp b
  have dis : Disjoint (f y) (f z) := by
    rw [← e]
    exact sdiff_disjoint
  have ne : y ≠ z := by
    rintro rfl
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (f y).card by rw [sz y hy]; decide)
    exact Finset.disjoint_left.mp dis hw hw
  refine ⟨y,hy,z,hz,ne,dis,?_⟩
  exact eq_of_subset_of_card_le (union_subset (sub y hy) (sub z hz))
    (by rw [card_union_of_disjoint dis,sz y hy,sz z hz,sc])

noncomputable abbrev evens (A : Finset (Fin n)) (x h : Fin n) := nb G (rest G A x) h
noncomputable abbrev odds (A : Finset (Fin n)) (x h : Fin n) :=
  lowerSet G (rest G A x) \ evens G A x h

structure Label (A : Finset (Fin n)) (x h : Fin n) : Prop extends Center G A x where
  ht : h ∈ nb G A x
  low : evens G A x h ⊆ lowerSet G (rest G A x)

namespace Label
variable (D : Label G A x h)
include D

lemma odd_size : (odds G A x h).card = 4 := by
  unfold odds
  rw [card_sdiff_of_subset D.low,(Twelve.sizes G (Center.twelve G D.toCenter)).1,
    Center.four G D.toCenter D.ht]

lemma split (y : Fin n) : deg G (lowerSet G (rest G A x)) y =
    deg G (evens G A x h) y + deg G (odds G A x h) y :=
  split_degree G _ _ _ y (union_sdiff_of_subset D.low).symm disjoint_sdiff

lemma high_odd (hy : y ∈ upperSet G (rest G A x)) : deg G (odds G A x h) y ≤ 1 := by
  have r := (mem_filter.mp hy).1
  obtain ⟨ya,yx,xy⟩ := (mem_rest G).mp r
  have sep : ¬G.Adj h y := by
    intro e
    have low := (mem_filter.mp (D.low ((mem_nb G).mpr ⟨r,e⟩))).2
    have high := (mem_filter.mp hy).2
    omega
  obtain ⟨ha,xh⟩ := (mem_nb G).mp D.ht
  have ne : h ≠ y := by rintro rfl; exact xy xh
  have c := (Center.codegree G D.toCenter ha ya ne sep).1
  obtain ⟨u,hu⟩ := card_pos.mp c
  obtain ⟨uh,uy⟩ := mem_inter.mp hu
  rw [incident G (Center.thin G D.toCenter) D.mem D.ht] at uh
  have ux : u ≠ x := by rintro rfl; exact xy ((mem_nb G).mp uy).2.symm
  have e : 1 ≤ deg G (evens G A x h) y := card_pos.mpr
    ⟨u,(mem_nb G).mpr ⟨(mem_insert.mp uh).resolve_left ux,((mem_nb G).mp uy).2⟩⟩
  have two := ((Twelve.degrees G (Center.twelve G D.toCenter)).2 y hy).2
  have := split G D y
  omega

lemma from_even (hy : y ∈ evens G A x h) : deg G (odds G A x h) y = 2 := by
  have two := ((Twelve.degrees G (Center.twelve G D.toCenter)).1 y (D.low hy)).2
  have := split G D y
  have zero : deg G (evens G A x h) y = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro b hb
    obtain ⟨be,yb⟩ := (mem_nb G).mp hb
    obtain ⟨yr,hy⟩ := (mem_nb G).mp hy
    obtain ⟨br,hb⟩ := (mem_nb G).mp be
    exact Center.thin G D.toCenter h (mem_inter.mp D.ht).2 y ((mem_rest G).mp yr).1
      b ((mem_rest G).mp br).1 hy hb yb
  omega

lemma odd_independent (hy : y ∈ odds G A x h) (hz : z ∈ odds G A x h) : ¬G.Adj y z := by
  have upper (a : Fin n) (ha : a ∈ odds G A x h) : deg G (evens G A x h) a ≤ 2 := by
    have := split G D a
    have := ((Twelve.degrees G (Center.twelve G D.toCenter)).1 a (mem_sdiff.mp ha).1).2
    omega
  have e := sum_congr (s₁ := evens G A x h) rfl (fun _ he => from_even G D he)
  have flip : (∑ a ∈ evens G A x h, deg G (odds G A x h) a) =
      ∑ a ∈ odds G A x h, deg G (evens G A x h) a := edge_sum G _ _
  have ev : (evens G A x h).card = 4 := Center.four G D.toCenter D.ht
  rw [flip,sum_const,smul_eq_mul,ev] at e
  have l := fixed (deg G (evens G A x h)) 2 upper (by rw [odd_size G D,e]) hy
  have := split G D y
  have := ((Twelve.degrees G (Center.twelve G D.toCenter)).1 y (mem_sdiff.mp hy).1).2
  intro yz
  have : 1 ≤ deg G (odds G A x h) y := card_pos.mpr ⟨z,(mem_nb G).mpr ⟨hz,yz⟩⟩
  omega

lemma label_pairs :
    ∃ y ∈ odds G A x h, ∃ z ∈ odds G A x h, y ≠ z ∧
      Disjoint (nb G (nb G A x) y) (nb G (nb G A x) z) ∧
      nb G (nb G A x) y ∪ nb G (nb G A x) z = (nb G A x).erase h := by
  let O := odds G A x h
  let T := nb G A x
  let F := fun y => nb G T y
  have low (y : Fin n) (hy : y ∈ O) : (F y).card = 2 :=
    Center.low_labels G D.toCenter (mem_sdiff.mp hy).1
  have sub (y : Fin n) (hy : y ∈ O) : F y ⊆ T.erase h := by
    intro a ha
    obtain ⟨at',ya⟩ := (mem_nb G).mp ha
    refine mem_erase.mpr ⟨?_,at'⟩
    rintro rfl
    exact (mem_sdiff.mp hy).2 ((mem_nb G).mpr ⟨(mem_filter.mp (mem_sdiff.mp hy).1).1,ya.symm⟩)
  refine disjoint_pairs F (odd_size G D)
    (by rw [card_erase_of_mem D.ht,Center.five G D.toCenter]) sub low ?_
  intro y hy z hz eq
  by_contra yz
  obtain ⟨a,b,ab,pair⟩ := card_eq_two.mp (low y hy)
  have ay : a ∈ F y := by rw [pair];simp
  have by' : b ∈ F y := by rw [pair];simp
  have az : a ∈ F z := eq ▸ ay
  have bz : b ∈ F z := eq ▸ by'
  obtain ⟨at',ya⟩ := (mem_nb G).mp ay
  obtain ⟨bt,yb⟩ := (mem_nb G).mp by'
  obtain ⟨aa,xa⟩ := (mem_nb G).mp at'
  obtain ⟨ba,xb⟩ := (mem_nb G).mp bt
  have bound := (Center.codegree G D.toCenter aa ba ab
    (Center.thin G D.toCenter x D.mem a aa b ba xa xb)).2
  obtain ⟨ya',yx,_⟩ := (mem_rest G).mp (mem_filter.mp (mem_sdiff.mp hy).1).1
  obtain ⟨za',zx,_⟩ := (mem_rest G).mp (mem_filter.mp (mem_sdiff.mp hz).1).1
  have inc : ({x,y,z} : Finset (Fin n)) ⊆ nb G A a ∩ nb G A b := by
    refine insert_subset (mem_inter.mpr ⟨(mem_nb G).mpr ⟨D.mem,xa.symm⟩,
      (mem_nb G).mpr ⟨D.mem,xb.symm⟩⟩) (insert_subset
      (mem_inter.mpr ⟨(mem_nb G).mpr ⟨ya',ya.symm⟩,(mem_nb G).mpr ⟨ya',yb.symm⟩⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_nb G).mpr ⟨za',((mem_nb G).mp az).2.symm⟩,
        (mem_nb G).mpr ⟨za',((mem_nb G).mp bz).2.symm⟩⟩)))
  have bad := (card_le_card inc).trans bound
  simp [yx.symm,zx.symm,yz] at bad

lemma impossible : False := by
  obtain ⟨y,yo,z,zo,yz,dis,pair⟩ := label_pairs G D
  obtain ⟨ya,yx,xy⟩ := (mem_rest G).mp (mem_filter.mp (mem_sdiff.mp yo).1).1
  obtain ⟨za,zx,xz⟩ := (mem_rest G).mp (mem_filter.mp (mem_sdiff.mp zo).1).1
  obtain ⟨u,hu⟩ := card_pos.mp
    (Center.codegree G D.toCenter ya za yz (odd_independent G D yo zo)).1
  obtain ⟨uy,uz⟩ := mem_inter.mp hu
  obtain ⟨ua,yu⟩ := (mem_nb G).mp uy
  have zu := ((mem_nb G).mp uz).2
  have ux : u ≠ x := by rintro rfl; exact xy yu.symm
  have xu : ¬G.Adj x u := by
    intro xu
    have ut := (mem_nb G).mpr ⟨ua,xu⟩
    exact Finset.disjoint_left.mp dis ((mem_nb G).mpr ⟨ut,yu⟩) ((mem_nb G).mpr ⟨ut,zu⟩)
  have ur := (mem_rest G).mpr ⟨ua,ux,xu⟩
  have ul : u ∈ lowerSet G (rest G A x) := by
    by_contra miss
    have high : u ∈ upperSet G (rest G A x) := mem_filter.mpr ⟨ur,(Twelve.grade G (Center.twelve G D.toCenter) ur).resolve_left
      (fun d => miss (mem_filter.mpr ⟨ur,d⟩))⟩
    exact yz (Finset.card_le_one.mp (high_odd G D high)
      y ((mem_nb G).mpr ⟨yo,yu.symm⟩) z ((mem_nb G).mpr ⟨zo,zu.symm⟩))
  have degree := Center.low_labels G D.toCenter ul
  obtain ⟨v,vm⟩ := card_pos.mp (show 0 < ((nb G (nb G A x) u).erase h).card by
    rw [card_erase_of_mem (show h ∈ nb G (nb G A x) u from (mem_nb G).mpr ⟨D.ht,by
      by_contra no
      have m : u ∈ odds G A x h := mem_sdiff.mpr ⟨ul,fun e => no ((mem_nb G).mp e).2.symm⟩
      exact odd_independent G D yo m yu⟩),show (nb G (nb G A x) u).card = 2 from degree]
    decide)
  obtain ⟨vh,vn⟩ := mem_erase.mp vm
  obtain ⟨vt,uv⟩ := (mem_nb G).mp vn
  have hit : v ∈ nb G (nb G A x) y ∪ nb G (nb G A x) z := pair.symm ▸ mem_erase.mpr ⟨vh,vt⟩
  have va := (mem_inter.mp vt).2
  rcases mem_union.mp hit with vy|vz
  · exact Center.thin G D.toCenter y ya u ua v va yu ((mem_nb G).mp vy).2 uv
  exact Center.thin G D.toCenter z za u ua v va zu ((mem_nb G).mp vz).2 uv

end Label
end E151Next.Frontier14.Six

namespace E151Next.Frontier14
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Frontier14.Six
open scoped Classical

/-- Every eighteen vertices contain six vertices avoiding every
nontrivial maximal clique of the ambient graph. -/
theorem ramsey_six_exact {n : ℕ} (G : SimpleGraph (Fin n)) : Ramsey G 6 18 := by
  intro A sz
  by_contra! miss
  have bad : Avoid G A 6 := by
    intro S sub safe
    by_contra! large
    exact miss S sub large safe
  have eq : A.card = 18 := by have := limit G bad (ramsey_six G); omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have d : Center G A x := ⟨bad,eq,hx⟩
  obtain ⟨h,ht,lo⟩ := Center.zero_label G d
  exact Label.impossible G (A := A) (x := x) (h := h) ⟨d,ht,lo⟩

end E151Next.Frontier14
#print axioms E151Next.Frontier14.ramsey_six_exact
