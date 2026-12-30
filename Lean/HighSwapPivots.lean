import HighSwap

namespace E151Next.HighSwap

open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n))

/-- Two-step witnesses for an outside vertex. -/
noncomputable def W (u y : Fin n) := (N G u).filter (G.Adj y)

/-- Every maximal clique created on adding y uses the pivot x. -/
def Marks (u y x : Fin n) : Prop :=
  G.Adj y x ∧ ∀ q, G.IsBigMaximalClique q → q ⊆ insert y (N G u) → x ∈ q

/-- A witness not joined to the pivot. -/
def Gap (u y x w : Fin n) : Prop :=
  w ∈ W G u y ∧ w ≠ x ∧ ¬ G.Adj x w

def Firm (u y x : Fin n) : Prop :=
  Marks G u y x ∧ (Bare G y x ∨ ∀ w, ¬ Gap G u y x w)

def Loose (u y x : Fin n) : Prop :=
  Marks G u y x ∧ (∀ a b, Gap G u y x a → Gap G u y x b → a = b) ∧
    ∀ a, Gap G u y x a → ∀ b ∈ W G u y, ¬ G.Adj a b

/-- Prices in half units. A firm pivot is exclusive and a loose one
can be shared with at most one other outside vertex. -/
noncomputable def price (u y x : Fin n) : ℕ :=
  if Firm G u y x then 2 else if Loose G u y x then 1 else 0

lemma large_set (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 1))
    (S : Finset (Fin n)) (sz : d + 1 ≤ S.card) :
    ∃ q, G.IsBigMaximalClique q ∧ q ⊆ S := by
  by_contra miss
  have hit : G.IsCliqueTransversal Sᶜ := by
    intro q hq
    by_contra! skip
    apply miss
    refine ⟨q,hq,?_⟩
    intro v hv
    exact not_not.mp (fun h => skip v hv (mem_compl.mpr h))
  apply bad
  refine (csInf_le' (show Sᶜ.card ∈ {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}
    from ⟨Sᶜ, hit, rfl⟩)).trans ?_
  rw [card_compl,Fintype.card_fin]
  exact Nat.sub_le_sub_left sz n

/-- Two different outside vertices marking the same pivot force
a clique containing both, and a witness missing that pivot. -/
private lemma collide (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 1))
    {u x y z : Fin n} (hd : (N G u).card = d) (hx : x ∈ N G u)
    (hy : y ∈ outer G u) (hz : z ∈ outer G u) (yz : y ≠ z)
    (my : Marks G u y x) (mz : Marks G u z x) :
    G.Adj y z ∧ ∃ w, Gap G u y x w ∧ G.Adj z w ∧
      ∀ t, G.Adj y t → G.Adj z t → Loose G u y x → ¬ G.Adj t w := by
  have yn : y ∉ N G u := fun h => (mem_filter.mp hy).2.2 ((memN G).mp h)
  have zn : z ∉ N G u := fun h => (mem_filter.mp hz).2.2 ((memN G).mp h)
  have sz : d + 1 ≤ (insert y (insert z ((N G u).erase x))).card := by
    have ye : y ∉ insert z ((N G u).erase x) := by simp [yz,yn]
    have ze : z ∉ (N G u).erase x := by simp [zn]
    rw [card_insert_of_notMem ye,card_insert_of_notMem ze,card_erase_of_mem hx,hd]
    omega
  obtain ⟨q,hq,sub⟩ := large_set G bad _ sz
  have split (a : Fin n) (ha : a ∈ q) : a = y ∨ a = z ∨ a ∈ (N G u).erase x := by
    simpa only [mem_insert] using sub ha
  have xq : x ∉ q := by
    intro h
    rcases split x h with h|h|h
    · exact my.1.ne h.symm
    · exact mz.1.ne h.symm
    exact (mem_erase.mp h).1 rfl
  have yq : y ∈ q := by
    by_contra m
    apply xq
    apply mz.2 q hq
    intro a ha
    rcases (split a ha).resolve_left (fun e => m (e ▸ ha)) with h|h
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_of_mem_erase h)
  have zq : z ∈ q := by
    by_contra m
    apply xq
    apply my.2 q hq
    intro a ha
    rcases split a ha with h|h|h
    · exact mem_insert.mpr (.inl h)
    · exact (m (h ▸ ha)).elim
    exact mem_insert_of_mem (mem_of_mem_erase h)
  obtain ⟨w,wq,nxw⟩ := escapes_neighbor G x q hq
  have wy : w ≠ y := by rintro rfl; exact nxw my.1.symm
  have wz : w ≠ z := by rintro rfl; exact nxw mz.1.symm
  obtain ⟨wx,wn⟩ := mem_erase.mp (((split w wq).resolve_left wy).resolve_left wz)
  have gap : Gap G u y x w :=
    ⟨mem_filter.mpr ⟨wn,hq.1.1 yq wq (Ne.symm wy)⟩,wx,nxw⟩
  refine ⟨hq.1.1 yq zq yz,w,gap,hq.1.1 zq wq (Ne.symm wz),?_⟩
  intro t yt zt loose tw
  obtain ⟨a,aq,nta⟩ := escapes_neighbor G t q hq
  have ay : a ≠ y := by rintro rfl; exact nta yt.symm
  have az : a ≠ z := by rintro rfl; exact nta zt.symm
  have an := mem_of_mem_erase (((split a aq).resolve_left ay).resolve_left az)
  have aw : a ≠ w := by rintro rfl; exact nta tw
  have aW : a ∈ W G u y := mem_filter.mpr ⟨an,hq.1.1 yq aq (Ne.symm ay)⟩
  exact loose.2.2 w gap a aW (hq.1.1 wq aq (Ne.symm aw))

private lemma firm_excludes (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 1))
    {u x y z : Fin n} (hd : (N G u).card = d) (hx : x ∈ N G u)
    (hy : y ∈ outer G u) (hz : z ∈ outer G u) (yz : y ≠ z)
    (my : Firm G u y x) (mz : Marks G u z x) : False := by
  obtain ⟨adj,w,gap,_⟩ := collide G bad hd hx hy hz yz my.1 mz
  rcases my.2 with bare|full
  · exact bare.2 z adj mz.1.symm
  exact full w gap

private lemma loose_two (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 1))
    {u x : Fin n} (hd : (N G u).card = d) (hx : x ∈ N G u) :
    ((outer G u).filter (fun y => Loose G u y x)).card ≤ 2 := by
  let S := (outer G u).filter (fun y => Loose G u y x)
  change S.card ≤ 2
  by_cases h : S.card ≤ 1
  · omega
  obtain ⟨y,z,hy,hz,yz⟩ := one_lt_card_iff.mp (lt_of_not_ge h)
  obtain ⟨yo,ly⟩ := mem_filter.mp hy
  obtain ⟨zo,lz⟩ := mem_filter.mp hz
  have sub : S ⊆ ({y,z} : Finset (Fin n)) := by
    intro t ht
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    obtain ⟨to',lt'⟩ := mem_filter.mp ht
    obtain ⟨_,w,gw,_,only⟩ := collide G bad hd hx yo zo yz ly.1 lz.1
    obtain ⟨yt,a,ga,ta,_⟩ := collide G bad hd hx yo to' (Ne.symm hn.1) ly.1 lt'.1
    have zt := (collide G bad hd hx zo to' (Ne.symm hn.2) lz.1 lt'.1).1
    exact only t yt zt ly ((ly.2.1 a w ga gw) ▸ ta)
  exact (card_le_card sub).trans (by simp [yz])

theorem price_column (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 1))
    {u x : Fin n} (hd : (N G u).card = d) (hx : x ∈ N G u) :
    (∑ y ∈ outer G u, price G u y x) ≤ 2 := by
  by_cases firm : ∃ y ∈ outer G u, Firm G u y x
  · obtain ⟨y,hy,fy⟩ := firm
    rw [sum_eq_single_of_mem y hy]
    · simp [price,fy]
    intro z hz zy
    have no := firm_excludes G bad hd hx hy hz (Ne.symm zy) fy
    have nf : ¬ Firm G u z x := fun h => no h.1
    have nl : ¬ Loose G u z x := fun h => no h.1
    simp [price,nf,nl]
  have eq (y : Fin n) (hy : y ∈ outer G u) :
      price G u y x = if Loose G u y x then 1 else 0 := by
    have nf : ¬ Firm G u y x := fun h => firm ⟨y,hy,h⟩
    simp [price,nf]
  rw [sum_congr rfl eq,← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact loose_two G bad hd hx

end E151Next.HighSwap

#print axioms E151Next.HighSwap.price_column
