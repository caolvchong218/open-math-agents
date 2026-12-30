import High14LowerSixBase
namespace E151Next.Frontier14.Six
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {A B C : Finset (Fin n)}
    {x y z : Fin n}

lemma fixed (f : Fin n → ℕ) (k : ℕ) (bound : ∀ y ∈ A, f y ≤ k)
    (total : A.card*k ≤ ∑ y ∈ A, f y) (hx : x ∈ A) : f x = k := by
  have a := sum_le_sum (s := A.erase x) (fun y hy => bound y (mem_of_mem_erase hy))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hx,Nat.sub_mul,one_mul] at a
  rw [← add_sum_erase A f hx] at total
  have h := bound x hx
  have b := Nat.mul_le_mul_right k (show 1 ≤ A.card from card_pos.mpr ⟨x,hx⟩)
  omega

lemma small_four (thin : Thin G B) (sz : B.card = 4)
    (many : 8 ≤ ∑ y ∈ B, deg G B y) (hx : x ∈ B) : deg G B x = 2 := by
  have le (a : Fin n) (ha : a ∈ B) : deg G B a ≤ 2 := by
    by_contra! large
    have sub : nb G B a ⊆ B.erase a := by
      intro p hp
      obtain ⟨pb,ap⟩ := (mem_nb G).mp hp
      exact mem_erase.mpr ⟨ap.ne.symm,pb⟩
    have sz' : (B.erase a).card = 3 := by rw [card_erase_of_mem ha,sz]
    have eq := eq_of_subset_of_card_le sub (by unfold deg at large; omega)
    have cap (y : Fin n) (hy : y ∈ B.erase a) : deg G B y ≤ 1 := by
      rw [← eq] at hy
      obtain ⟨yb,ay⟩ := (mem_nb G).mp hy
      have h : nb G B y ⊆ {a} := by
        intro t ht
        obtain ⟨tb,yt⟩ := (mem_nb G).mp ht
        apply mem_singleton.mpr
        by_contra ne
        have ta : t ∈ nb G B a := by rw [eq]; exact mem_erase.mpr ⟨ne,tb⟩
        exact thin a ha y yb t tb ay ((mem_nb G).mp ta).2 yt
      simpa [deg] using card_le_card h
    have h := sum_le_sum (s := B.erase a) cap
    rw [sum_const,smul_eq_mul,sz'] at h
    rw [← add_sum_erase B (deg G B) ha] at many
    have d : deg G B a = 3 := by unfold deg; rw [eq,sz']
    omega
  exact fixed (deg G B) 2 le (by omega) hx

lemma split_degree (A B C : Finset (Fin n)) (x : Fin n)
    (eq : A = B ∪ C) (dis : Disjoint B C) :
    deg G A x = deg G B x + deg G C x := by
  unfold deg nb
  rw [eq,inter_union_distrib_left,card_union_of_disjoint
    (dis.mono inter_subset_right inter_subset_right)]

noncomputable abbrev lowerSet (B : Finset (Fin n)) := B.filter fun y => deg G B y = 3
noncomputable abbrev upperSet (B : Finset (Fin n)) := B.filter fun y => deg G B y = 4

structure Twelve (B : Finset (Fin n)) : Prop where
  thin : Thin G B
  bad : Avoid G B 5
  sz : B.card = 12
  total : (∑ y ∈ B, deg G B y) = 40

namespace Twelve
variable (D : Twelve G B)
include D

lemma grade (hy : y ∈ B) : deg G B y = 3 ∨ deg G B y = 4 := by
  have := upper G D.bad y
  have := lower G D.bad (ramsey_four G) hy
  have := D.sz
  omega

lemma union : B = lowerSet G B ∪ upperSet G B := by
  apply Subset.antisymm
  · intro y hy
    exact mem_union.mpr ((grade G D hy).imp (fun h => mem_filter.mpr ⟨hy,h⟩)
      (fun h => mem_filter.mpr ⟨hy,h⟩))
  exact union_subset (filter_subset _ _) (filter_subset _ _)

omit D in
lemma disjoint (B : Finset (Fin n)) : Disjoint (lowerSet G B) (upperSet G B) := by
  apply Finset.disjoint_left.mpr
  intro a l h
  have := (mem_filter.mp l).2
  have := (mem_filter.mp h).2
  omega

lemma sizes : (lowerSet G B).card = 8 ∧ (upperSet G B).card = 4 := by
  have h := D.total
  have part : (∑ y ∈ B, deg G B y) =
      (∑ y ∈ lowerSet G B, deg G B y) + (∑ y ∈ upperSet G B, deg G B y) := by
    rw [← sum_union (disjoint G B),← union G D]
  rw [sum_congr (s₁ := lowerSet G B) rfl (fun _ hy => (mem_filter.mp hy).2),
    sum_congr (s₁ := upperSet G B) rfl (fun _ hy => (mem_filter.mp hy).2),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at part
  have a := card_union_of_disjoint (disjoint G B)
  rw [← union G D,D.sz] at a
  omega

lemma low_upper (hy : y ∈ lowerSet G B) : deg G (upperSet G B) y ≤ 1 := by
  obtain ⟨yb,yl⟩ := mem_filter.mp hy
  have rsize : (rest G B y).card = 8 := by
    have := size G yb
    have := D.sz
    omega
  have sub : rest G B y ⊆ B := (erase_subset _ _).trans sdiff_subset
  have rbound := eight G (avoid_rest G D.bad yb) rsize (thin_sub G D.thin sub)
  have del := delete G D.thin yb
  rw [D.total] at del
  have mult : (∑ v ∈ nb G B y, deg G B v) =
      ((nb G B y).card * 3 + deg G (upperSet G B) y) := by
    have eq : nb G (upperSet G B) y = (nb G B y).filter fun v => deg G B v = 4 := by
      ext a
      simp only [mem_nb,upperSet,mem_filter]
      tauto
    change _ = (nb G B y).card * 3 + (nb G (upperSet G B) y).card
    rw [eq,card_filter, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    have := grade G D (mem_inter.mp ha).2
    split <;> omega
  change (nb G B y).card = 3 at yl
  omega

lemma degrees :
    (∀ y ∈ lowerSet G B, deg G (upperSet G B) y = 1 ∧ deg G (lowerSet G B) y = 2) ∧
    (∀ y ∈ upperSet G B, deg G (upperSet G B) y = 2 ∧ deg G (lowerSet G B) y = 2) := by
  have parts (a : Fin n) := split_degree G B _ _ a (union G D) (disjoint G B)
  have flip : (∑ y ∈ lowerSet G B, deg G (upperSet G B) y) =
      ∑ y ∈ upperSet G B, deg G (lowerSet G B) y := edge_sum G _ _
  have le := sum_le_sum (s := lowerSet G B) (fun y hy => low_upper G D hy)
  obtain ⟨l,h⟩ := sizes G D
  rw [sum_const,smul_eq_mul,l] at le
  have total := sum_congr (s₁ := upperSet G B) rfl (fun y _ => parts y)
  rw [sum_congr (s₁ := upperSet G B) rfl (fun _ hy => (mem_filter.mp hy).2),
    sum_const,smul_eq_mul,h,sum_add_distrib] at total
  have two (a : Fin n) (ha : a ∈ upperSet G B) : deg G (upperSet G B) a = 2 :=
    small_four G (thin_sub G D.thin (filter_subset _ _)) h (by omega) ha
  have r : (∑ y ∈ upperSet G B, deg G (upperSet G B) y) = 8 := by
    rw [sum_congr (s₁ := upperSet G B) rfl (fun y hy => two y hy),sum_const,smul_eq_mul,h]
  rw [r] at total
  constructor
  · intro y hy
    have eq := fixed (deg G (upperSet G B)) 1 (fun _ m => low_upper G D m)
      (by rw [l,flip]; exact Nat.le_of_eq (by omega)) hy
    have := parts y
    have := (mem_filter.mp hy).2
    exact ⟨eq,by omega⟩
  intro y hy
  have := parts y
  have := (mem_filter.mp hy).2
  exact ⟨two y hy,by have := two y hy; omega⟩

end Twelve
end E151Next.Frontier14.Six
#print axioms E151Next.Frontier14.Six.Twelve.degrees

namespace E151Next.Frontier14.Six
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {A B C : Finset (Fin n)} {x y z h : Fin n}

lemma incident (thin : Thin G A) (hx : x ∈ A) (hy : y ∈ nb G A x) :
    nb G A y = insert x (nb G (rest G A x) y) := by
  obtain ⟨ya,xy⟩ := (mem_nb G).mp hy
  ext p
  simp only [mem_nb,mem_insert,mem_rest]
  constructor
  · rintro ⟨pa,yp⟩
    by_cases px : p = x
    · exact .inl px
    exact .inr ⟨⟨pa,px,fun xp => thin x hx y ya p pa xy xp yp⟩,yp⟩
  rintro (rfl|⟨⟨pa,_,_⟩,yp⟩)
  · exact ⟨hx,xy.symm⟩
  exact ⟨pa,yp⟩

structure Center (A : Finset (Fin n)) (x : Fin n) : Prop where
  bad : Avoid G A 6
  sz : A.card = 18
  mem : x ∈ A

namespace Center
variable (D : Center G A x)
include D

lemma five : (nb G A x).card = 5 := regular G D.bad D.sz D.mem
lemma thin : Thin G A := triangle_free G D.bad D.sz
lemma twelve : Twelve G (rest G A x) := by
  have sub : rest G A x ⊆ A := (erase_subset _ _).trans sdiff_subset
  have sz := size G D.mem
  have d := regular G D.bad D.sz D.mem
  have total := D.sz
  have sum := delete G (thin G D) D.mem
  have all := sum_congr (s₁ := A) rfl (fun _ hy => regular G D.bad D.sz hy)
  have near := sum_congr (s₁ := nb G A x) rfl
    (fun _ hy => regular G D.bad D.sz (mem_inter.mp hy).2)
  rw [sum_const,smul_eq_mul,D.sz] at all
  rw [sum_const,smul_eq_mul,five G D] at near
  exact ⟨thin_sub G (thin G D) sub,avoid_rest G D.bad D.mem,by omega,by omega⟩

lemma codegree (hy : y ∈ A) (hz : z ∈ A) (ne : y ≠ z) (sep : ¬G.Adj y z) :
    1 ≤ (nb G A y ∩ nb G A z).card ∧ (nb G A y ∩ nb G A z).card ≤ 2 := by
  have d := regular G D.bad D.sz hy
  have e := regular G D.bad D.sz hz
  have c := separate G D.bad (ramsey_four G) hy hz ne sep
  have r := (mem_rest G).mpr ⟨hz,ne.symm,sep⟩
  have a := residual_degree G hy r
  have b := upper G (avoid_rest G D.bad hy) z
  have := D.sz
  omega

lemma labels (hy : y ∈ rest G A x) :
    deg G (rest G A x) y + deg G (nb G A x) y = 5 := by
  have e : nb G (nb G A x) y = nb G A x ∩ nb G A y := by
    ext p
    simp only [mem_inter]
    tauto
  have r := residual_degree G D.mem hy
  rw [regular G D.bad D.sz ((mem_rest G).mp hy).1,← e] at r
  exact r

lemma low_labels (hy : y ∈ lowerSet G (rest G A x)) :
    deg G (nb G A x) y = 2 := by
  obtain ⟨yr,yd⟩ := mem_filter.mp hy
  have := labels G D yr
  omega

lemma zero_label :
    ∃ h ∈ nb G A x, nb G (rest G A x) h ⊆ lowerSet G (rest G A x) := by
  let R := rest G A x
  let W := upperSet G R
  let T := nb G A x
  have inc (w : Fin n) (hw : w ∈ W) : deg G T w = 1 := by
    obtain ⟨wr,wd⟩ := mem_filter.mp hw
    have sum : deg G R w + deg G T w = 5 := labels G D wr
    omega
  have count := sum_congr (s₁ := W) rfl inc
  have flip : (∑ w ∈ W, deg G T w) = ∑ h ∈ T, deg G W h := edge_sum G W T
  rw [flip,sum_const,smul_eq_mul] at count
  obtain ⟨h,ht,zero⟩ : ∃ h ∈ T, deg G W h = 0 := by
    by_contra! miss
    have a := sum_le_sum (s := T) (f := fun _ => 1) (g := deg G W)
      (fun h ht => Nat.one_le_iff_ne_zero.mpr (miss h ht))
    rw [sum_const,smul_eq_mul] at a
    have st : T.card = 5 := five G D
    have sw : W.card = 4 := (Twelve.sizes G (twelve G D)).2
    omega
  refine ⟨h,ht,?_⟩
  intro a ha
  obtain ⟨ar,ha⟩ := (mem_nb G).mp ha
  refine mem_filter.mpr ⟨ar,(Twelve.grade G (twelve G D) ar).resolve_right ?_⟩
  intro d
  have m : a ∈ nb G W h := (mem_nb G).mpr ⟨mem_filter.mpr ⟨ar,d⟩,ha⟩
  exact (notMem_empty _ ((card_eq_zero.mp (show (nb G W h).card = 0 from zero)) ▸ m))

lemma four (ht : h ∈ nb G A x) : (nb G (rest G A x) h).card = 4 := by
  have eq := regular G D.bad D.sz (mem_inter.mp ht).2
  unfold deg at eq
  rw [incident G (thin G D) D.mem ht,card_insert_of_notMem
    (fun m => ((mem_rest G).mp (mem_inter.mp m).2).2.1 rfl)] at eq
  exact Nat.succ.inj eq

end Center
end E151Next.Frontier14.Six
#print axioms E151Next.Frontier14.Six.Center.zero_label
