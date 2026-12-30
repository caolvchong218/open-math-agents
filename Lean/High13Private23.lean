import High13Match23

namespace E151Next.NearFlow.Match23
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U S P L : Finset (Fin n)} {z : Fin n}

theorem private_count (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (ls : L ⊆ active G U z)
    (lim : ∀ R ⊆ L, Clean61 G R → R.card ≤ 3)
    (sl : S ⊆ L) (no : Clean61 G S) (sz : S.card = 3)
    (pb : P ⊆ L \ S) (private_one : ∀ x ∈ P, (S.filter (Bare G x)).card = 1) :
    P.card + (P.filter (fun x => bareCore G U x = 1)).card ≤ 4 := by
  have ex (x : Fin n) (hx : x ∈ P) : ∃ t, S.filter (Bare G x) = {t} :=
    card_eq_one.mp (private_one x hx)
  choose! f hf using ex
  have ft (x : Fin n) (hx : x ∈ P) : f x ∈ S ∧ Bare G x (f x) := by
    apply mem_filter.mp
    rw [hf x hx]
    exact mem_singleton_self _
  have pl (x : Fin n) (hx : x ∈ P) := (mem_sdiff.mp (pb hx)).1
  have pn (x : Fin n) (hx : x ∈ P) := (mem_sdiff.mp (pb hx)).2
  have ca (x : Fin n) (hx : x ∈ P) (y : Fin n) (hy : y ∈ S) (ne : y ≠ f x) :
      CleanPair G x y := by
    refine ⟨fun e => pn x hx (e.symm ▸ hy),?_⟩
    intro b
    have m := mem_filter.mpr ⟨hy,b⟩
    rw [hf x hx,mem_singleton] at m
    exact ne m
  have inj : Set.InjOn f (P : Set (Fin n)) := by
    intro x hx y hy eq
    by_contra ne
    let T := S.erase (f x)
    have th : T ⊆ S := erase_subset _ _
    have cl : Clean61 G T := fun a ha b hb => no _ (th ha) _ (th hb)
    have yr := insert61 G (x := y) cl (by
      intro w hw
      exact (ca y hy w (th hw) (by rw [← eq]; exact (mem_erase.mp hw).1)).2)
    have xr := insert61 G (x := x) yr (by
      intro w hw
      rcases mem_insert.mp hw with wy|hw
      · subst w
        intro bad
        have same := (ft y hy).2.1
        rw [← eq] at same
        exact bad.2 (f x) (ft x hx).2.1 same
      exact (ca x hx w (th hw) (mem_erase.mp hw).1).2)
    have upper := lim _ (insert_subset (pl x hx) (insert_subset (pl y hy) (th.trans sl))) xr
    have xn : x ∉ T := fun h => pn x hx (th h)
    have yn : y ∉ T := fun h => pn y hy (th h)
    rw [card_insert_of_notMem (show x ∉ insert y T by simp [ne,xn]),card_insert_of_notMem yn] at upper
    have tcard : T.card = 2 := by unfold T; rw [card_erase_of_mem (ft x hx).1,sz]
    omega
  have ub : P.card ≤ S.card := card_le_card_of_injOn f (fun x hx => (ft x hx).1) inj
  let B := P.filter (fun x => bareCore G U x = 1)
  have small := card_le_card (show B ⊆ P from filter_subset _ _)
  change P.card + B.card ≤ 4
  by_contra! big
  obtain ⟨x,y,xm,ym,xy⟩ := one_lt_card_iff.mp (by omega : 1 < B.card)
  obtain ⟨xp,xb⟩ := mem_filter.mp xm
  obtain ⟨yp,yb⟩ := mem_filter.mp ym
  have more : (P \ {x,y}).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset (insert_subset xp (singleton_subset_iff.mpr yp))]
    simp only [card_pair xy]
    omega
  obtain ⟨r,rm⟩ := more
  obtain ⟨rp,ne⟩ := mem_sdiff.mp rm
  simp only [mem_insert,mem_singleton,not_or] at ne
  have edge (a : Fin n) (ha : a ∈ P) : Pair G U z {a,f a} :=
    ⟨insert_subset (ls (pl a ha)) (singleton_subset_iff.mpr (ls (sl (ft a ha).1))),
      a,by simp,f a,by simp,(ft a ha).2⟩
  have separate (a : Fin n) (ha : a ∈ P) (da : bareCore G U a = 1)
      (b : Fin n) (hb : b ∈ P) (ab : a ≠ b) : Apart G {a,f a} {b,f b} := by
    have nd : f a ≠ f b := fun e => ab (inj ha hb e)
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> subst i <;> subst j
    · refine ⟨ab,?_⟩
      intro br
      let C := (N G a ∩ U).filter (Bare G a)
      have fu := active_sub G (ls (sl (ft a ha).1))
      have ju := active_sub G (ls (pl b hb))
      have fm : f a ∈ C := mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr (ft a ha).2.1,fu⟩,(ft a ha).2⟩
      have jm : b ∈ C := mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,ju⟩,br⟩
      have e := card_le_one.mp (show C.card ≤ 1 from da.le) _ jm _ fm
      exact pn b hb (e.symm ▸ (ft a ha).1)
    · exact ca _ ha _ (ft _ hb).1 nd.symm
    · exact back G (ca _ hb _ (ft _ ha).1 nd)
    exact ⟨nd,no _ (ft _ ha).1 _ (ft _ hb).1⟩
  exact impossible G D hz hd (edge x xp) (edge y yp) (edge r rp)
    (separate x xp xb y yp xy) (separate x xp xb r rp (Ne.symm ne.1))
    (separate y yp yb r rp (Ne.symm ne.2))

end E151Next.NearFlow.Match23
#print axioms E151Next.NearFlow.Match23.private_count
