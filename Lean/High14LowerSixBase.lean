import High14LowerRamsey

namespace E151Next.Frontier14.Six
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {A B C : Finset (Fin n)}
    {x y z : Fin n} {k m d : ℕ}

noncomputable abbrev nb (A : Finset (Fin n)) (x : Fin n) := N G x ∩ A
noncomputable abbrev deg (A : Finset (Fin n)) (x : Fin n) := (nb G A x).card
noncomputable abbrev rest (A : Finset (Fin n)) (x : Fin n) := (A \ N G x).erase x
def Avoid (A : Finset (Fin n)) (k : ℕ) := ∀ S ⊆ A, Safe G S → S.card < k
def Thin (A : Finset (Fin n)) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, G.Adj x y → G.Adj x z → ¬ G.Adj y z

lemma mem_nb : y ∈ nb G A x ↔ y ∈ A ∧ G.Adj x y := by
  simp only [nb, mem_inter,memN,and_comm]
lemma mem_rest : y ∈ rest G A x ↔ y ∈ A ∧ y ≠ x ∧ ¬G.Adj x y := by
  simp only [rest,mem_erase,mem_sdiff,memN]
  tauto

lemma upper (bad : Avoid G A k) (x : Fin n) :
    deg G A x < k := bad _ inter_subset_right (neighbourhood G inter_subset_left)

lemma limit (bad : Avoid G A k) (r : Ramsey G k m) : A.card < m := by
  by_contra! large
  obtain ⟨T,ts,big,s⟩ := r A large
  exact (bad T ts s).not_ge big

lemma size (hx : x ∈ A) : (rest G A x).card + 1 + deg G A x = A.card := by
  have := card_sdiff_add_card_inter A (N G x)
  rw [inter_comm] at this
  unfold rest deg nb
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨hx,fun h => ((memN G).mp h).ne rfl⟩)]
  have pos : 0 < (A \ N G x).card :=
    card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun h => ((memN G).mp h).ne rfl⟩⟩
  omega

lemma one (x : Fin n) : Safe G {x} := by
  intro q hq sq
  have h := card_le_card sq
  rw [card_singleton] at h
  have := hq.2
  omega

lemma avoid_rest (bad : Avoid G A (k+1)) (hx : x ∈ A) : Avoid G (rest G A x) k := by
  intro S sub s
  have xn : x ∉ S := fun h => (mem_rest G |>.mp (sub h)).2.1 rfl
  have inc : {x} ∪ S ⊆ A :=
    union_subset (singleton_subset_iff.mpr hx) (fun _ h => ((mem_rest G).mp (sub h)).1)
  have h := bad _ inc (join G (one G x) s (by
    intro u hu v hv
    obtain rfl := mem_singleton.mp hu
    exact ((mem_rest G).mp (sub hv)).2.2))
  rw [singleton_union,card_insert_of_notMem xn] at h
  omega

lemma lower (bad : Avoid G A (k+1)) (r : Ramsey G k m) (hx : x ∈ A) :
    A.card ≤ deg G A x + m := by
  have := limit G (avoid_rest G bad hx) r
  have := size G hx
  omega

lemma separate (bad : Avoid G A (k+2)) (r : Ramsey G k m)
    (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) (xy : ¬G.Adj x y) :
    A.card + (nb G A x ∩ nb G A y).card ≤ deg G A x + deg G A y + m + 1 := by
  have yr := (mem_rest G).mpr ⟨hy,ne.symm,xy⟩
  have h := lower G (avoid_rest G bad hx) r yr
  have cut : nb G (rest G A x) y = nb G A y \ nb G A x := by
    ext a
    simp only [mem_nb,mem_rest,mem_sdiff]
    constructor
    · tauto
    rintro ⟨⟨ha,ya⟩,no⟩
    exact ⟨⟨ha,by rintro rfl;exact xy ya.symm,fun xa => no ⟨ha,xa⟩⟩,ya⟩
  have split := card_sdiff_add_card_inter (nb G A y) (nb G A x)
  rw [inter_comm] at split
  have eq := size G hx
  unfold deg at *
  rw [cut] at h
  omega

lemma triangle_free (bad : Avoid G A 6) (sz : A.card = 18) : Thin G A := by
  intro u hu v hv w hw uv uw vw
  let S := A \ (nb G A u ∪ nb G A v)
  have big : 9 ≤ S.card := by
    have a := upper G bad u
    have b := upper G bad v
    have both : 1 ≤ (nb G A u ∩ nb G A v).card :=
      card_pos.mpr ⟨w,mem_inter.mpr ⟨(mem_nb G).mpr ⟨hw,uw⟩,(mem_nb G).mpr ⟨hw,vw⟩⟩⟩
    have := card_union_add_card_inter (nb G A u) (nb G A v)
    unfold S
    rw [card_sdiff_of_subset (show nb G A u ∪ nb G A v ⊆ A from union_subset inter_subset_right inter_subset_right)]
    unfold deg at a b
    omega
  obtain ⟨T,sub,ts,free⟩ := ramsey_four G S big
  have two : Safe G {u,v} :=
    neighbourhood G (x := w) (insert_subset ((memN G).mpr uw.symm)
      (singleton_subset_iff.mpr ((memN G).mpr vw.symm)))
  have inc : {u,v} ∪ T ⊆ A :=
    union_subset (insert_subset hu (singleton_subset_iff.mpr hv)) (sub.trans sdiff_subset)
  have apart (a : Fin n) (ha : a ∈ ({u,v} : Finset (Fin n))) (b : Fin n) (hb : b ∈ T) :
      ¬G.Adj a b := by
    intro ab
    obtain ⟨ba,bn⟩ := mem_sdiff.mp (sub hb)
    rcases mem_insert.mp ha with rfl|a'
    · exact bn (mem_union_left _ ((mem_nb G).mpr ⟨ba,ab⟩))
    obtain rfl := mem_singleton.mp a'
    exact bn (mem_union_right _ ((mem_nb G).mpr ⟨ba,ab⟩))
  have dis : Disjoint ({u,v} : Finset (Fin n)) T := by
    apply Finset.disjoint_left.mpr
    intro a ha at'
    rcases mem_insert.mp ha with rfl|a'
    · exact apart v (by simp) a at' uv.symm
    obtain rfl := mem_singleton.mp a'
    exact apart u (by simp) a at' uv
  have h := bad _ inc (join G two free apart)
  rw [card_union_of_disjoint dis,card_pair uv.ne] at h
  omega

lemma thin_sub (thin : Thin G A) (sub : B ⊆ A) : Thin G B :=
  fun x hx y hy z hz => thin x (sub hx) y (sub hy) z (sub hz)

lemma residual_degree (hx : x ∈ A) (hy : y ∈ rest G A x) :
    deg G (rest G A x) y + (nb G A x ∩ nb G A y).card = deg G A y := by
  have xy := ((mem_rest G).mp hy).2.2
  have cut : nb G (rest G A x) y = nb G A y \ nb G A x := by
    ext a
    simp only [mem_nb,mem_rest,mem_sdiff]
    constructor
    · tauto
    rintro ⟨⟨ha,ya⟩,no⟩
    exact ⟨⟨ha,by rintro rfl;exact xy ya.symm,fun xa => no ⟨ha,xa⟩⟩,ya⟩
  unfold deg
  rw [cut,inter_comm (nb G A x)]
  exact card_sdiff_add_card_inter _ _

/-- Edges deleted with a closed neighbourhood. The neighbours are
independent, so their degrees count each deleted edge exactly once. -/
lemma delete (thin : Thin G A) (hx : x ∈ A) :
    (∑ y ∈ rest G A x, deg G (rest G A x) y) + 2 * (∑ y ∈ nb G A x, deg G A y) =
      ∑ y ∈ A, deg G A y := by
  let T := nb G A x
  let R := rest G A x
  have part : A \ T = insert x R := by
    ext y
    simp only [T,R,mem_sdiff,mem_nb,mem_insert,mem_rest]
    by_cases eq : y = x
    · subst y
      simp [hx]
    tauto
  have xn : x ∉ R := fun h => ((mem_rest G).mp h).2.1 rfl
  have degR (y : Fin n) (hy : y ∈ R) : deg G A y = deg G R y + deg G T y := by
    have e : nb G T y = nb G A x ∩ nb G A y := by
      ext p
      simp only [T,mem_inter]
      tauto
    unfold deg
    rw [e]
    exact (residual_degree G hx hy).symm
  have degT (y : Fin n) (hy : y ∈ T) : deg G A y = deg G R y + 1 := by
    obtain ⟨ya,xy⟩ := (mem_nb G).mp hy
    have e : nb G A y = insert x (nb G R y) := by
      ext p
      simp only [R,mem_nb,mem_insert,mem_rest]
      constructor
      · rintro ⟨pa,yp⟩
        by_cases px : p = x
        · exact .inl px
        exact .inr ⟨⟨pa,px,fun xp => thin x hx y ya p pa xy xp yp⟩,yp⟩
      rintro (rfl|⟨⟨pa,_,_⟩,yp⟩)
      · exact ⟨hx,xy.symm⟩
      exact ⟨pa,yp⟩
    unfold deg
    rw [e,card_insert_of_notMem (fun h => xn (mem_inter.mp h).2)]
  have cut : (∑ y ∈ R, deg G T y) = ∑ y ∈ T, deg G R y := edge_sum G R T
  have h := sum_sdiff (show T ⊆ A from inter_subset_right) (f := deg G A)
  rw [part,sum_insert xn,sum_congr rfl degR,sum_add_distrib,cut] at h
  have sizeT := sum_congr (s₁ := T) rfl degT
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at sizeT
  change (∑ y ∈ R, deg G R y) + 2 * (∑ y ∈ T, deg G A y) = _
  change T.card + ((∑ y ∈ R, deg G R y) + ∑ y ∈ T, deg G R y) + (∑ y ∈ T, deg G A y) = _ at h
  change (∑ y ∈ T, deg G A y) = (∑ y ∈ T, deg G R y) + T.card at sizeT
  omega


private lemma two : Ramsey G 2 3 := by
  intro S hs
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,z,hy,hz,yz⟩ := one_lt_card_iff.mp (show 1 < (S.erase x).card by
    rw [card_erase_of_mem hx]; omega)
  by_cases xy : G.Adj x y
  · by_cases xz : G.Adj x z
    · exact ⟨{y,z},insert_subset (mem_of_mem_erase hy) (singleton_subset_iff.mpr (mem_of_mem_erase hz)),
        by simp [yz],neighbourhood G (x := x) (insert_subset ((memN G).mpr xy)
          (singleton_subset_iff.mpr ((memN G).mpr xz)))⟩
    refine ⟨{x} ∪ {z},union_subset (singleton_subset_iff.mpr hx)
      (singleton_subset_iff.mpr (mem_of_mem_erase hz)),by simp [(mem_erase.mp hz).1.symm],?_⟩
    exact join G (one G x) (one G z) (by simpa using xz)
  refine ⟨{x} ∪ {y},union_subset (singleton_subset_iff.mpr hx)
    (singleton_subset_iff.mpr (mem_of_mem_erase hy)),by simp [(mem_erase.mp hy).1.symm],?_⟩
  exact join G (one G x) (one G y) (by simpa using xy)

lemma low_bound (bad : Avoid G A (k+2)) (r : Ramsey G k m) (thin : Thin G A)
    (sz : 2*d + m + 1 ≤ A.card) (hx : x ∈ A) :
    ((nb G A x).filter fun y => deg G A y ≤ d).card ≤ 1 := by
  by_contra! large
  obtain ⟨y,z,hy,hz,yz⟩ := one_lt_card_iff.mp large
  obtain ⟨hy,ylo⟩ := mem_filter.mp hy
  obtain ⟨hz,zlo⟩ := mem_filter.mp hz
  obtain ⟨ya,xy⟩ := (mem_nb G).mp hy
  obtain ⟨za,xz⟩ := (mem_nb G).mp hz
  have := separate G bad r ya za yz (thin x hx y ya z za xy xz)
  have : 1 ≤ (nb G A y ∩ nb G A z).card := card_pos.mpr
    ⟨x,mem_inter.mpr ⟨(mem_nb G).mpr ⟨hx,xy.symm⟩,(mem_nb G).mpr ⟨hx,xz.symm⟩⟩⟩
  omega

lemma lower_sum (S : Finset (Fin n)) (f : Fin n → ℕ)
    (lo : ∀ a ∈ S, d ≤ f a) :
    S.card * (d+1) ≤ (∑ a ∈ S, f a) + (S.filter (fun a => f a ≤ d)).card := by
  rw [card_filter, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => by have := lo x hx; split <;> omega

lemma eight (bad : Avoid G A 4) (sz : A.card = 8) (thin : Thin G A) :
    20 ≤ ∑ x ∈ A, deg G A x := by
  let L := A.filter (fun y => deg G A y ≤ 2)
  have lo (x : Fin n) (hx : x ∈ A) : 2 ≤ deg G A x := by
    have := lower G bad (ramsey_three G) hx
    omega
  have bound (x : Fin n) (hx : x ∈ A) : deg G L x ≤ 1 := by
    have e : nb G L x = (nb G A x).filter fun y => deg G A y ≤ 2 := by
      ext y
      simp only [L,mem_nb,mem_filter]
      tauto
    unfold deg
    rw [e]
    exact low_bound G bad (d := 2) (two G) thin (by omega) hx
  have h := sum_le_sum (s := A) bound
  have flip : (∑ x ∈ A, deg G L x) = ∑ y ∈ L, deg G A y := edge_sum G A L
  rw [flip,sum_const,smul_eq_mul] at h
  have l := sum_le_sum (s := L) (fun x hx => lo x (mem_filter.mp hx).1)
  rw [sum_const,smul_eq_mul] at l
  have val := lower_sum A (deg G A) lo
  change A.card * (2+1) ≤ (∑ x ∈ A, deg G A x) + L.card at val
  omega

/-- The putative eighteen-vertex obstruction is regular of degree five. -/
lemma regular (bad : Avoid G A 6) (sz : A.card = 18) (hx : x ∈ A) :
    deg G A x = 5 := by
  have lo (y : Fin n) (hy : y ∈ A) : 4 ≤ deg G A y := by
    have := lower G bad (ramsey_five G) hy
    omega
  have hi (y : Fin n) (_ : y ∈ A) : deg G A y ≤ 5 := Nat.le_of_lt_succ (upper G bad y)
  by_contra ne
  have dx : deg G A x = 4 := by have := lo x hx; have := hi x hx; omega
  have thin := triangle_free G bad sz
  have l := low_bound G bad (d := 4) (ramsey_four G) thin (by omega) hx
  have high := lower_sum (nb G A x) (deg G A) (d := 4)
    (fun _ hy => lo _ (mem_inter.mp hy).2)
  change (nb G A x).card = 4 at dx
  have rs : (rest G A x).card = 13 := by
    have h := size G hx
    unfold deg at h
    omega
  have rslo (y : Fin n) (hy : y ∈ rest G A x) : 4 ≤ deg G (rest G A x) y := by
    have := lower G (avoid_rest G bad hx) (ramsey_four G) hy
    omega
  have a := sum_le_sum (s := rest G A x) rslo
  rw [sum_const,smul_eq_mul] at a
  have b := sum_le_sum (s := A.erase x) (fun y hy => hi y (mem_of_mem_erase hy))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at b
  have rem := delete G thin hx
  rw [← add_sum_erase A (deg G A) hx] at rem
  change (nb G A x).card = 4 at dx
  have dd : deg G A x = 4 := dx
  omega

end E151Next.Frontier14.Six
#print axioms E151Next.Frontier14.Six.regular
#print axioms E151Next.Frontier14.Six.eight
