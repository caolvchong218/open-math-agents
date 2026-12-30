import High14LowerTrellis
import High14LowerCritical

namespace E151Next.Frontier14.Slope.Single
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.NearFlow (bareCore spill cross rough)
open E151Next.NearFlow.Press22 (spokes spokes_ind spokes_link)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b w v x y : Fin n}
open Doubled (doubles)
open Clean (pile)
open Trellis (Rules)


private lemma occupancy (T : Setup G U z h k a b) :
    (rows G U a b h).card + (rows G U a b k).card ≤
      10 + (doubles G U z h k a b).card := by
  let L := N G z \ U
  have size : L.card = 10 := by
    unfold L
    rw [card_sdiff,T.hd,inter_comm U,T.pair]
    simp [T.hk]
  have colCost (w : Fin n) (hw : w ∈ L) :
      (col G U a b h w).card + (col G U a b k w).card ≤
      1 + if (pile G U a b h k w).card = 2 then 1 else 0 := by
    have d : Disjoint (pile G U a b h k w) ((N G z).erase w) :=
      Finset.disjoint_left.mpr fun _ p r =>
        (mem_sdiff.mp (T.combined hw p).1).2 (mem_of_mem_erase r)
    have lim : (pile G U a b h k w).card ≤ 2 := by
      by_contra! large
      have sz : 14 ≤ (pile G U a b h k w ∪ (N G z).erase w).card := by
        rw [card_union_of_disjoint d,card_erase_of_mem (mem_sdiff.mp hw).1,T.hd]; omega
      obtain ⟨q,hq,sq⟩ := large_set G (d := 13) T.bad _ sz
      exact JointColumns.block_safe G (T.block hw) q hq sq
    have eq : (pile G U a b h k w).card = (col G U a b h w).card + (col G U a b k w).card :=
      card_union_of_disjoint (T.disjoint_cols hw)
    split <;> omega
  have tot := sum_le_sum (s := L) colCost
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter,size] at tot
  exact (Nat.add_le_add (T.row_bound T.hmem) (T.row_bound T.kmem)).trans tot

private lemma solo (T : Setup G W z h k a b)
    (hw : w ∈ N G z \ W) (hv : v ∈ N G z \ W)
    (xw : x ∈ pile G W a b h k w) (xv : x ∈ pile G W a b h k v) : w = v := by
  by_contra ne
  exact (mem_sdiff.mp hv).2 ((T.combined hw xw).2.2 v
    (mem_erase.mpr ⟨Ne.symm ne,(mem_sdiff.mp hv).1⟩) (T.combined hv xv).2.1.1)

private lemma crossPair (T : Rules G W z h k a b) (sub : W ⊆ U)
    (wd : w ∈ doubles G W z h k a b) (vd : v ∈ doubles G W z h k a b) (wv : w ≠ v) :
    ∃ x ∈ spokes G U a h, ∃ y ∈ U, Bare G x y ∧
      ((x ∈ pile G W a b h k w ∧ y ∈ pile G W a b h k v) ∨
       (x ∈ pile G W a b h k v ∧ y ∈ pile G W a b h k w)) := by
  obtain ⟨hw,sw⟩ := mem_filter.mp wd
  obtain ⟨hv,sv⟩ := mem_filter.mp vd
  have cr : ∃ x ∈ pile G W a b h k w, ∃ y ∈ pile G W a b h k v, Bare G x y := by
    apply Clean.collide T.toSetup hw hv sw sv wv
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨t,tagX,only⟩ := T.tagged hw sw hx
      exact ⟨t,tagX,fun u hu => only u (mem_of_mem_erase hu)⟩
    obtain ⟨t,tagX,only⟩ := T.tagged hv sv hx
    exact ⟨t,tagX,fun u hu => only u (mem_erase.mpr
      ⟨(mem_erase.mp hu).1,mem_of_mem_erase (mem_of_mem_erase hu)⟩)⟩
  obtain ⟨x,xw,y,yv,xy⟩ := cr
  have xu := sub (mem_sdiff.mp (T.combined hw xw).1).1
  have yu := sub (mem_sdiff.mp (T.combined hv yv).1).1
  obtain ⟨i,xi,_⟩ := T.tagged hw sw xw
  obtain ⟨j,yj,_⟩ := T.tagged hv sv yv
  rcases xi.1 with hi|ki
  · subst i
    exact ⟨x,mem_filter.mpr ⟨xu,xi.2.1,xi.2.2.1 rfl⟩,y,yu,xy,Or.inl ⟨xw,yv⟩⟩
  rcases yj.1 with hj|kj
  · subst j
    exact ⟨y,mem_filter.mpr ⟨yu,yj.2.1,yj.2.2.1 rfl⟩,x,xu,bare_reverse G xy,Or.inr ⟨yv,xw⟩⟩
  subst i
  subst j
  exact False.elim (xy.2 k xi.2.1.symm yj.2.1.symm)

theorem crossCost (T : Rules G W z h k a b) (sub : W ⊆ U) :
    (doubles G W z h k a b).card * ((doubles G W z h k a b).card-1) ≤
      2 * ∑ x ∈ spokes G U a h, bareCore G U x := by
  let C := doubles G W z h k a b
  let P := pile G W a b h k
  let S := C.sigma fun i => C.erase i
  let R := (spokes G U a h).sigma fun x => (N G x ∩ U).filter (Bare G x)
  let B := (univ : Finset Bool) ×ˢ R
  have get (q : (i : Fin n) × Fin n) (hq : q ∈ S) : ∃ e ∈ B,
      (if e.1 then (e.2.1 ∈ P q.1 ∧ e.2.2 ∈ P q.2) else
        (e.2.1 ∈ P q.2 ∧ e.2.2 ∈ P q.1)) := by
    obtain ⟨i,j⟩ := q
    obtain ⟨im,jm⟩ := mem_sigma.mp hq
    obtain ⟨ji,jm⟩ := mem_erase.mp jm
    obtain ⟨x,xs,y,yu,br,m⟩ := crossPair G T sub im jm ji.symm
    have r : (⟨x,y⟩ : (x : Fin n) × Fin n) ∈ R :=
      mem_sigma.mpr ⟨xs,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,yu⟩,br⟩⟩
    rcases m with m|m
    · exact ⟨(true,⟨x,y⟩),mem_product.mpr ⟨mem_univ _,r⟩,by simpa [P] using m⟩
    exact ⟨(false,⟨x,y⟩),mem_product.mpr ⟨mem_univ _,r⟩,by simpa [P] using m⟩
  let _ : Nonempty (Fin n) := ⟨z⟩
  choose! f hf rel using get
  have inj : Set.InjOn f (↑S : Set ((i : Fin n) × Fin n)) := by
    rintro ⟨i,j⟩ ij ⟨r,s⟩ rs eq
    have p := rel _ ij
    have q := rel _ rs
    rw [eq] at p
    obtain ⟨iC,jm⟩ := mem_sigma.mp ij
    obtain ⟨rC,sm⟩ := mem_sigma.mp rs
    have jC := mem_of_mem_erase jm
    have sC := mem_of_mem_erase sm
    have ident {i j x : Fin n} (ii : i ∈ C) (jj : j ∈ C) (xi : x ∈ P i) (xj : x ∈ P j) :
        i = j := solo G T.toSetup (mem_filter.mp ii).1 (mem_filter.mp jj).1 xi xj
    split_ifs at p q
    · have ir := ident iC rC p.1 q.1
      have js := ident jC sC p.2 q.2
      simp; exact ⟨ir,js⟩
    · have ir := ident iC rC p.2 q.2
      have js := ident jC sC p.1 q.1
      simp; exact ⟨ir,js⟩
  have bound : S.card ≤ B.card := card_le_card_of_injOn f (fun _ h => hf _ h) inj
  have sc : S.card = C.card * (C.card-1) := by
    unfold S
    rw [card_sigma,sum_congr rfl (fun _ hi => card_erase_of_mem hi),sum_const,smul_eq_mul]
  have bc : B.card = 2 * ∑ x ∈ spokes G U a h, bareCore G U x := by
    unfold B R
    rw [card_product,card_univ,Fintype.card_bool,card_sigma]
    rfl
  rw [sc,bc] at bound
  exact bound

lemma wide (T : Rules G U z h k a b) :
    (N G h ∩ U).card + (N G k ∩ U).card ≤ 13 + (doubles G U z h k a b).card := by
  have ah := card_sdiff_add_card_inter (N G h ∩ U) {a,b}
  have ak := card_sdiff_add_card_inter (N G k ∩ U) {a,b}
  have left := card_le_card (show (N G h ∩ U) ∩ {a,b} ⊆ ({a,b} : Finset (Fin n)) from inter_subset_right)
  have na : ¬ G.Adj a k := fun e => T.hk (slot_own G T.ax (mem_inter.mp T.kmem).1 e).symm
  have right := card_le_card (show (N G k ∩ U) ∩ {a,b} ⊆ ({b} : Finset (Fin n)) by
    intro x xm
    obtain ⟨xu,xp⟩ := mem_inter.mp xm
    exact (mem_insert.mp xp).resolve_left fun eq => na ((memN G).mp (eq ▸ (mem_inter.mp xu).1)).symm)
  rw [card_pair T.ab] at left
  rw [card_singleton] at right
  have n := occupancy G T.toSetup
  unfold rows at n
  omega

theorem strong (T : Rules G W z h k a b) (sub : W ⊆ U)
    (val : 15 ≤ (N G h ∩ W).card + (N G k ∩ W).card) :
    (1 ≤ ∑ x ∈ spokes G U a h, bareCore G U x) ∧
    (16 ≤ (N G h ∩ W).card + (N G k ∩ W).card →
      3 ≤ ∑ x ∈ spokes G U a h, bareCore G U x) := by
  have wc := wide G T
  have co := crossCost G T sub
  constructor
  · have l : 2 ≤ (doubles G W z h k a b).card := by omega
    have := Nat.mul_le_mul l (show 1 ≤ (doubles G W z h k a b).card - 1 by omega)
    omega
  intro big
  have l : 3 ≤ (doubles G W z h k a b).card := by omega
  have := Nat.mul_le_mul l (show 2 ≤ (doubles G W z h k a b).card - 1 by omega)
  omega

end E151Next.Frontier14.Slope.Single
#print axioms E151Next.Frontier14.Slope.Single.strong
