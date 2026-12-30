import High14Upper74Bare
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels
namespace BarePaths
variable {z x y v : Fin n} {S R : Finset (Fin n)}

/-- A bare path on three vertices puts every active vertex into one
of the endpoint fibres or into one of the endpoint neighbourhoods. -/
private lemma crowded (D : Frontier14.Data G U) (hd : (N G z).card = 11)
    (sub : S ⊆ active G U z) (big : 9 ≤ S.card)
    (hv : v ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (bx : Bare G v x) (by' : Bare G v y) (xy : x ≠ y) :
    tag G z x ≠ tag G z y ∧ (fibre G S z x).card = 3 := by
  let A := S.filter (Bare G x)
  let B := S.filter (Bare G y)
  have av : v ∈ A := mem_filter.mpr ⟨hv,bare_reverse G bx⟩
  have bv : v ∈ B := mem_filter.mpr ⟨hv,bare_reverse G by'⟩
  have overlap : 0 < (A ∩ B).card := card_pos.mpr ⟨v,mem_inter.mpr ⟨av,bv⟩⟩
  have total := card_union_add_card_inter A B
  have a : A.card ≤ 2 := two G D hd sub x
  have b : B.card ≤ 2 := two G D hd sub y
  have inc : S ⊆ (fibre G S z x ∪ fibre G S z y) ∪ (A ∪ B) := by
    intro r hr
    by_cases rx : tag G z r = tag G z x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr,rx⟩))
    by_cases ry : tag G z r = tag G z y
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,ry⟩))
    rcases path_cover G D hd sub hx hy hr bx by' xy rx ry with m|m
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hr,m⟩))
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hr,m⟩))
  have h := (card_le_card inc).trans (card_union_le _ _)
  have fx := fibre_bound G D hd sub hx
  have fy := fibre_bound G D hd sub hy
  have f := card_union_le (fibre G S z x) (fibre G S z y)
  refine ⟨?_,by omega⟩
  intro eq
  have eq' : fibre G S z x = fibre G S z y := by unfold fibre; rw [eq]
  rw [eq',union_idempotent] at h
  omega

private lemma all_or_none (D : Frontier14.Data G U) (hd : (N G z).card = 11)
    (sub : S ⊆ active G U z) (rs : R ⊆ S) (ne : R.Nonempty)
    (regular : ∀ x ∈ R, 2 ≤ (R.filter (Bare G x)).card) : R = S := by
  refine Subset.antisymm rs ?_
  intro r hr
  by_contra out
  obtain ⟨v,hv,good⟩ : ∃ v ∈ R,
      ∀ x ∈ R, Bare G v x → tag G z r ≠ tag G z x := by
    by_cases e : ∃ v ∈ R, tag G z v = tag G z r
    · obtain ⟨v,hv,eq⟩ := e
      refine ⟨v,hv,fun x _ bx => ?_⟩
      rw [← eq]
      exact tag_different G sub (rs hv) bx
    push Not at e
    obtain ⟨v,hv⟩ := ne
    exact ⟨v,hv,fun x h _ => Ne.symm (e x h)⟩
  have free (x : Fin n) (hx : x ∈ R) : ¬ Bare G x r := by
    intro b
    have inc : insert r (R.filter (Bare G x)) ⊆ S.filter (Bare G x) :=
      insert_subset (mem_filter.mpr ⟨hr,b⟩) (filter_subset_filter _ rs)
    have le := (card_le_card inc).trans (two G D hd sub x)
    rw [card_insert_of_notMem (fun m => out (mem_filter.mp m).1)] at le
    have := regular x hx
    omega
  obtain ⟨x,y,xm,ym,xy⟩ := one_lt_card_iff.mp (regular v hv)
  obtain ⟨xr,bx⟩ := mem_filter.mp xm
  obtain ⟨yr,by'⟩ := mem_filter.mp ym
  exact (path_cover G D hd sub (rs xr) (rs yr) hr bx by' xy (good x xr bx) (good y yr by')).elim
    (free x xr) (free y yr)

/-- A nonempty regular subgraph of the bare graph exhausts the active
set. If there were nine vertices, every two-edge path would have ends
in distinct fibres of size three, which is incompatible with the cover. -/
theorem dense_small (D : Frontier14.Data G U) (hd : (N G z).card = 11)
    (sub : S ⊆ active G U z) (rs : R ⊆ S) (ne : R.Nonempty)
    (regular : ∀ x ∈ R, 2 ≤ (R.filter (Bare G x)).card) :
    R = S ∧ S.card ≤ 8 := by
  have eq := all_or_none G D hd sub rs ne regular
  subst R
  refine ⟨rfl,?_⟩
  by_contra! big
  obtain ⟨v,hv⟩ := ne
  obtain ⟨x,y,xm,ym,xy⟩ := one_lt_card_iff.mp (regular v hv)
  obtain ⟨hx,bx⟩ := mem_filter.mp xm
  obtain ⟨hy,by'⟩ := mem_filter.mp ym
  have sz := (crowded G D hd sub big hv hx hy bx by' xy).2
  obtain ⟨u,w,um,wm,uw⟩ := one_lt_card_iff.mp (regular x hx)
  obtain ⟨hu,bu⟩ := mem_filter.mp um
  obtain ⟨hw,bw⟩ := mem_filter.mp wm
  have more : 0 < ((fibre G S z x).erase x).card := by
    rw [card_erase_of_mem (show x ∈ fibre G S z x from mem_filter.mpr ⟨hx,rfl⟩),sz]
    decide
  obtain ⟨r,hr⟩ := card_pos.mp more
  obtain ⟨rx,rf⟩ := mem_erase.mp hr
  obtain ⟨rs,eq⟩ := mem_filter.mp rf
  have ru : tag G z r ≠ tag G z u := fun e => tag_different G sub hx bu (eq.symm.trans e)
  have rw' : tag G z r ≠ tag G z w := fun e => tag_different G sub hx bw (eq.symm.trans e)
  rcases path_cover G D hd sub hu hw rs bu bw uw ru rw' with b|b
  · exact (crowded G D hd sub big hu rs hx b (bare_reverse G bu) rx).1 eq
  exact (crowded G D hd sub big hw rs hx b (bare_reverse G bw) rx).1 eq

end BarePaths
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.BarePaths.dense_small
