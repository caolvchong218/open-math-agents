import High13Ramsey

namespace E151Next.Outside.Labels

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U V : Finset (Fin n)} {z : Fin n}

noncomputable def slot (V : Finset (Fin n)) (z h : Fin n) :=
  (V \ N G z).filter fun u => (N G z).filter (G.Adj u) = {h}

noncomputable def pool (U V : Finset (Fin n)) (z : Fin n) :=
  (N G z ∩ U).biUnion (slot G V z)

lemma slot_own {h x : Fin n} (hx : x ∈ slot G V z h) {a : Fin n}
    (ha : a ∈ N G z) (xa : G.Adj x a) : a = h := by
  have e := mem_filter.mpr ⟨ha,xa⟩
  rwa [(mem_filter.mp hx).2,mem_singleton] at e

lemma slot_adj {h x : Fin n} (hx : x ∈ slot G V z h) : G.Adj x h :=
  (mem_filter.mp (show h ∈ (N G z).filter (G.Adj x) by
    rw [(mem_filter.mp hx).2]; simp)).2

lemma slot_unique {h k x : Fin n} (hx : x ∈ slot G V z h) (hx' : x ∈ slot G V z k) : h = k :=
  singleton_injective ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2)

lemma slot_cap (bad : ¬ G.cliqueTransversalNumber ≤ n - 13) {h : Fin n} (hn : h ∈ N G z) :
    (slot G V z h).card ≤ 13 - (N G z).card := by
  have safe : Safe G ((N G z).erase h ∪ slot G V z h) := by
    apply join G (neighbourhood G (erase_subset _ _))
      (neighbourhood G (x := h) (fun _ hx => (memN G).mpr (slot_adj G hx).symm))
    intro a ha x hx ax
    exact (mem_erase.mp ha).1 (slot_own G hx (mem_of_mem_erase ha) ax.symm)
  have dis : Disjoint ((N G z).erase h) (slot G V z h) :=
    Finset.disjoint_left.mpr fun _ h t =>
      (mem_sdiff.mp (mem_filter.mp t).1).2 (mem_of_mem_erase h)
  by_contra! big
  obtain ⟨q,hq,inc⟩ := large_set G (d := 12) bad ((N G z).erase h ∪ slot G V z h)
    (by rw [card_union_of_disjoint dis,card_erase_of_mem hn]; omega)
  exact safe q hq inc

theorem singles_cap_raw (bad : ¬ G.cliqueTransversalNumber ≤ n - 13) (U V : Finset (Fin n))
    (z : Fin n) :
    (∑ h ∈ N G z ∩ U, ((V \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card) ≤
      (13 - (N G z).card) * (N G z ∩ U).card := by
  trans ∑ _h ∈ N G z ∩ U, (13 - (N G z).card)
  · exact sum_le_sum fun _ h => slot_cap G bad (mem_inter.mp h).1
  simp [Nat.mul_comm]

theorem singles_cap (bad : ¬ G.cliqueTransversalNumber ≤ n - 13) (_zo : z ∉ U)
    (_sub : V ⊆ U) (_no : ∀ u ∈ V, ∀ v ∈ U, ¬ Bare G u v) :
    (∑ h ∈ N G z ∩ U, ((V \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card) ≤
      (13 - (N G z).card) * (N G z ∩ U).card := singles_cap_raw G bad U V z

lemma slot_free (zo : z ∉ U) (sub : V ⊆ U) (no : ∀ u ∈ V, ∀ v ∈ U, ¬ Bare G u v)
    {x h : Fin n} (hh : h ∈ N G z ∩ U) (hx : x ∈ slot G V z h) :
    x ∈ freeSet G z := by
  obtain ⟨xv,xn⟩ := mem_sdiff.mp (mem_filter.mp hx).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun e => zo (e ▸ sub xv),
    fun zx => xn ((memN G).mpr zx)⟩,?_⟩
  rintro ⟨q,hq,inc⟩
  have xq : x ∈ q := by
    obtain ⟨a,aq,na⟩ := escapes_neighbor G z q hq
    rcases mem_insert.mp (inc aq) with rfl|an
    · exact aq
    exact (na ((memN G).mp an)).elim
  apply no x xv h (mem_inter.mp hh).2
  refine ⟨slot_adj G hx,?_⟩
  intro w xw hw
  obtain ⟨a,aq,na⟩ := escapes_neighbor G w q hq
  have ax : a ≠ x := by rintro rfl; exact na xw.symm
  have eq := slot_own G hx ((mem_insert.mp (inc aq)).resolve_left ax)
    (hq.1.1 xq aq (Ne.symm ax))
  exact na (eq.symm ▸ hw.symm)

lemma pool_card (U V : Finset (Fin n)) (z : Fin n) :
    (pool G U V z).card =
      ∑ h ∈ N G z ∩ U, ((V \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card := by
  apply card_biUnion
  intro h _ k _ ne
  exact Finset.disjoint_left.mpr fun _ a b => ne (slot_unique G a b)

lemma extra_vertex {x y : Fin n} {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q)
    (xq : x ∈ q) (yq : y ∈ q) (xy : x ≠ y) (no : ¬ Bare G x y) :
    ∃ a ∈ q, a ≠ x ∧ a ≠ y := by
  by_contra miss
  refine no ⟨hq.1.1 xq yq xy,?_⟩
  intro t xt yt
  obtain ⟨a,aq,na⟩ := escapes_neighbor G t q hq
  exact miss ⟨a,aq,by rintro rfl; exact na xt.symm,by rintro rfl; exact na yt.symm⟩

theorem singles_one (bad : ¬ G.cliqueTransversalNumber ≤ n - 13) (zo : z ∉ U)
    (sub : V ⊆ U) (no : ∀ u ∈ V, ∀ v ∈ U, ¬ Bare G u v) (hd : (N G z).card = 11) :
    (∑ h ∈ N G z ∩ U, ((V \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card) ≤ 2 ∧
    ((∑ h ∈ N G z ∩ U, ((V \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card) = 2 →
      ∃ h ∈ N G z ∩ U, ((V \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card = 2) := by
  rw [← pool_card]
  rcases (pool G U V z).eq_empty_or_nonempty with emp|⟨x,xp⟩
  · simp [emp]
  obtain ⟨h,hh,hx⟩ := mem_biUnion.mp xp
  have eq : pool G U V z = slot G V z h := by
    refine Subset.antisymm ?_ (fun _ a => mem_biUnion.mpr ⟨h,hh,a⟩)
    intro y hy
    by_cases xy : x = y
    · exact xy ▸ hx
    obtain ⟨k,hk,ky⟩ := mem_biUnion.mp hy
    have xv := (mem_sdiff.mp (mem_filter.mp hx).1).1
    have yv := (mem_sdiff.mp (mem_filter.mp ky).1).1
    obtain ⟨q,hq,inc,xq,yq⟩ := free_clique G (d := 11) bad hd (slot_free G zo sub no hh hx)
      (slot_free G zo sub no hk ky) xy
    obtain ⟨a,aq,ax,ay⟩ := extra_vertex G hq xq yq xy (no x xv y (sub yv))
    have az := (mem_insert.mp ((mem_insert.mp (inc aq)).resolve_left ax)).resolve_left ay
    have ah := slot_own G hx az (hq.1.1 xq aq ax.symm)
    have ak := slot_own G ky az (hq.1.1 yq aq ay.symm)
    exact (ak.symm.trans ah) ▸ ky
  rw [eq]
  have cap := slot_cap G (V := V) bad (mem_inter.mp hh).1
  rw [hd] at cap
  exact ⟨cap,fun hcard => ⟨h,hh,hcard⟩⟩

end E151Next.Outside.Labels
#print axioms E151Next.Outside.Labels.singles_one
