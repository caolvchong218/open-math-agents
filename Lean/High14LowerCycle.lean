import High14LowerSeven
namespace E151Next.CoreLower.Seven
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical
variable {n : ℕ} {E : SimpleGraph (Fin n)} {B A T : Finset (Fin n)}
  {x y z a b c : Fin n} (H : Seven E B)
include H

lemma two_hit {q : Finset (Fin n)} (hq : E.IsBigMaximalClique q)
    (sub : q ⊆ A ∪ T) (ind : E.IsIndepSet (T : Set (Fin n))) :
    ∃ x ∈ A, ∃ y ∈ A, x ∈ q ∧ y ∈ q ∧ E.Adj x y := by
  have pair (u v : Fin n) (hu : u ∈ q) (hv : v ∈ q) (uv : E.Adj u v) : u ∈ A ∨ v ∈ A := by
    by_contra! h
    exact ind ((mem_union.mp (sub hu)).resolve_left h.1)
      ((mem_union.mp (sub hv)).resolve_left h.2) uv.ne uv
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := triple E H.no H.mini hq
  rcases pair i j hi hj ij with m|m
  · rcases pair j k hj hk jk with l|l
    · exact ⟨i,m,j,l,hi,hj,ij⟩
    exact ⟨i,m,k,l,hi,hk,ik⟩
  rcases pair i k hi hk ik with l|l
  · exact ⟨i,l,j,m,hi,hj,ij⟩
  exact ⟨j,m,k,l,hj,hk,jk⟩

lemma no_ind_three (sub : T ⊆ B) (sz : T.card = 3) (ind : E.IsIndepSet (T : Set (Fin n))) :
    False := by
  have size : (B \ T).card = 4 := by rw [card_sdiff_of_subset sub,H.size,sz]
  apply H.no_four sdiff_subset size
  intro x hx y hy ne
  have xb := (mem_sdiff.mp hx).1
  have yb := (mem_sdiff.mp hy).1
  have xt := (mem_sdiff.mp hx).2
  have yt := (mem_sdiff.mp hy).2
  obtain ⟨q,qs,hq⟩ := H.hit (union_subset
    (insert_subset xb (singleton_subset_iff.mpr yb)) sub)
    (by simp [insert_union,xt,yt,ne,sz])
  obtain ⟨a,ha,b,hb,_,_,ab⟩ := H.two_hit hq qs ind
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (ab.ne rfl).elim
  · exact ab
  · exact ab.symm
  exact (ab.ne rfl).elim

lemma missed_pair (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (m : ¬ E.Adj x y) (l : ¬ E.Adj x z) : E.Adj y z := by
  by_contra bad
  apply H.no_ind_three (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
    (by simp [xy,xz,yz])
  intro i hi j hj _ ij
  simp only [mem_coe,mem_insert,mem_singleton] at hi hj
  have d := ij.ne
  have ji := ij.symm
  grind

private lemma cycle_closes (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (ha : a ∈ B) (hb : b ∈ B)
    (xy : E.Adj x y) (xz : E.Adj x z) (ab : E.Adj a b)
    (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) (za : z ≠ a) (zb : z ≠ b)
    (yz : y ≠ z)
    (noa : ¬ E.Adj x a) (nob : ¬ E.Adj x b)
    (na : ¬ E.Adj y a) (nb : ¬ E.Adj z b) : E.Adj y z := by
  by_contra miss
  have ind : E.IsIndepSet (({y,z} : Finset (Fin n)) : Set (Fin n)) := by
    intro i hi j hj _ e
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    have ne := e.ne
    have sym := e.symm
    grind
  have sz : 5 ≤ (({x,a,b} : Finset (Fin n)) ∪ {y,z}).card := by
    have dis : Disjoint ({x,a,b} : Finset (Fin n)) {y,z} := by
      apply Finset.disjoint_left.mpr
      intro w hw hyz
      simp only [mem_insert,mem_singleton] at hw hyz
      have nx := xy.ne
      have nz := xz.ne
      grind
    rw [card_union_of_disjoint dis]
    simp [xa,xb,ab.ne,yz]
  obtain ⟨q,qs,hq⟩ := H.hit (union_subset
    (insert_subset hx (insert_subset ha (singleton_subset_iff.mpr hb)))
    (insert_subset hy (singleton_subset_iff.mpr hz))) sz
  obtain ⟨i,hi,j,hj,iq,jq,ij⟩ := H.two_hit hq qs ind
  simp only [mem_insert,mem_singleton] at hi hj
  have ji := ij.symm
  have nn := ij.ne
  have h : a ∈ q ∧ b ∈ q := by grind
  obtain ⟨k,kq,ak,bk⟩ := Dense.third E H.no H.mini hq h.1 h.2 ab.ne
  have ka := hq.1.1 kq h.1 ak.symm
  have kb := hq.1.1 kq h.2 bk.symm
  have m := qs kq
  simp only [mem_union,mem_insert,mem_singleton] at m
  grind

lemma no_three_missed (hx : x ∈ B) (sub : T ⊆ B) (sz : T.card = 3)
    (miss : ∀ y ∈ T, x ≠ y ∧ ¬ E.Adj x y) : False := by
  have xt : x ∉ T := fun xt => (miss x xt).1 rfl
  have cl : E.IsClique (T : Set (Fin n)) := fun y hy z hz yz =>
    H.missed_pair hx (sub hy) (sub hz) (miss y hy).1 (miss z hz).1 yz (miss y hy).2 (miss z hz).2
  let Y := B \ insert x T
  have card : Y.card = 3 := by
    unfold Y
    rw [card_sdiff_of_subset (insert_subset hx sub),card_insert_of_notMem xt,H.size,sz]
  have mem (y : Fin n) (hy : y ∈ Y) : y ∈ B ∧ x ≠ y ∧ y ∉ T := by
    obtain ⟨yb,ym⟩ := mem_sdiff.mp hy
    simp at ym
    exact ⟨yb,Ne.symm ym.1,ym.2⟩
  have select_miss (y : Fin n) (hy : y ∈ Y) : ∃ a ∈ T, ¬ E.Adj y a := by
    by_contra! all
    have m := mem y hy
    apply H.no_four (insert_subset m.1 sub) (by rw [card_insert_of_notMem m.2.2,sz])
    rw [coe_insert]
    exact cl.insert (fun v hv _ => all v hv)
  have edge (y : Fin n) (hy : y ∈ Y) : E.Adj x y := by
    by_contra no
    obtain ⟨a,ha,ya⟩ := select_miss y hy
    have m := mem y hy
    exact ya (H.missed_pair hx m.1 (sub ha) m.2.1 (miss a ha).1
      (fun eq => m.2.2 (eq.symm ▸ ha)) no (miss a ha).2)
  have ys : Y ⊆ B := sdiff_subset
  apply H.no_four (insert_subset hx ys)
    (by rw [card_insert_of_notMem (show x ∉ Y from fun h => (mem x h).2.1 rfl),card])
  rw [coe_insert]
  have inner : E.IsClique (Y : Set (Fin n)) := by
    intro y hy z hz yz
    obtain ⟨a,ha,ya⟩ := select_miss y hy
    obtain ⟨b,hb,zb⟩ := select_miss z hz
    have sep (v : Fin n) (hv : v ∈ Y) (u : Fin n) (hu : u ∈ T) : v ≠ u :=
      fun e => (mem v hv).2.2 (e.symm ▸ hu)
    by_cases eq : a = b
    · subst b
      exact H.missed_pair (sub ha) (ys hy) (ys hz) (sep y hy a ha).symm
        (sep z hz a ha).symm yz (fun e => ya e.symm) (fun e => zb e.symm)
    exact H.cycle_closes hx (ys hy) (ys hz) (sub ha) (sub hb) (edge y hy) (edge z hz)
      (cl ha hb eq) (miss a ha).1 (miss b hb).1 (sep y hy a ha) (sep y hy b hb)
      (sep z hz a ha) (sep z hz b hb) yz (miss a ha).2 (miss b hb).2 ya zb
  exact inner.insert (fun v hv _ => edge v hv)

/-- On seven residual vertices every vertex misses exactly two others.
This is the only part of the complementary seven-cycle description
needed in the global count. -/
theorem regular (hx : x ∈ B) : (B.filter (E.Adj x)).card = 4 := by
  have cap := at_most E H.robust hx
  have := H.size
  by_contra! neq
  let M := (B \ B.filter (E.Adj x)).erase x
  have big : 3 ≤ M.card := by
    unfold M
    rw [card_erase_of_mem (show x ∈ B \ B.filter (E.Adj x) from
      mem_sdiff.mpr ⟨hx,fun h => (mem_filter.mp h).2.ne rfl⟩),
      card_sdiff_of_subset (filter_subset _ _)]
    omega
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq big
  refine H.no_three_missed hx (sub.trans ((erase_subset _ _).trans sdiff_subset)) sz ?_
  intro y hy
  obtain ⟨yx,m⟩ := mem_erase.mp (sub hy)
  obtain ⟨yb,ym⟩ := mem_sdiff.mp m
  exact ⟨yx.symm,fun xy => ym (mem_filter.mpr ⟨yb,xy⟩)⟩

end E151Next.CoreLower.Seven
#print axioms E151Next.CoreLower.Seven.regular


namespace E151Next
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical
variable {n : ℕ}

namespace CoreLower.Support
variable {E : SimpleGraph (Fin n)} {U : Finset (Fin n)} {u x : Fin n}
  (D : Support E U)
include D

lemma common (sm : U.card ≤ 16) (hu : u ∈ U) (hx : x ∈ anti E U u) :
    c E u x = 4 := by
  have S : Seven E (anti E U u) :=
    ⟨D.no,D.mini,(D.regular sm hu).2.2,D.double sm hu⟩
  obtain ⟨xu,xn,ux⟩ := (in_anti E).mp hx
  have sub := (D.ins x xu).2
  have eq : N E x \ N E u = (anti E U u).filter (E.Adj x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨xy,ny⟩ := mem_sdiff.mp hy
      have yu : y ≠ u := by rintro rfl; exact ux ((memN E).mp xy).symm
      exact mem_filter.mpr ⟨(in_anti E).mpr ⟨sub xy,yu,fun e => ny ((memN E).mpr e)⟩,
        (memN E).mp xy⟩
    intro hy
    obtain ⟨m,xy⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨(memN E).mpr xy,fun e => ((in_anti E).mp m).2.2 ((memN E).mp e)⟩
  have inter : N E x ∩ N E u = (N E u).filter (E.Adj x) := by
    ext y
    simp [memN,and_comm]
  have count := card_sdiff_add_card_inter (N E x) (N E u)
  rw [eq,inter,S.regular hx,(D.regular sm xu).2.1] at count
  unfold c
  omega

lemma sum_vertex (sm : U.card ≤ 16) (hu : u ∈ U) : linkSum E u = 28 := by
  obtain ⟨_,du,db⟩ := D.regular sm hu
  have inc := (D.ins u hu).2
  have a (x : Fin n) (hx : x ∈ N E u) : (N E x ∩ U).card = 8 := by
    rw [inter_eq_left.mpr (D.ins x (inc hx)).2,(D.regular sm (inc hx)).2.1]
  have eq (x : Fin n) : (N E x ∩ N E u).card = c E u x := by
    unfold c
    congr 1
    ext y
    simp [memN,and_comm]
  have all := Outside.edge_sum E (N E u) U
  rw [sum_congr rfl a,sum_const,smul_eq_mul,du] at all
  simp only [eq] at all
  have sep : U \ N E u = insert u (anti E U u) := by
    ext y
    by_cases uy : y = u
    · subst y
      simp [hu,memN]
    simp [in_anti,memN,uy]
  have self : c E u u = 8 := by
    unfold c
    have eq : (N E u).filter (E.Adj u) = N E u := by ext y; simp [memN]
    rw [eq,du]
  have sum := sum_sdiff (f := c E u) inc
  rw [sep,sum_insert (show u ∉ anti E U u from fun h => ((in_anti E).mp h).2.1 rfl),self,
    sum_congr (s₁ := anti E U u) rfl (fun _ h => D.common sm hu h),sum_const,smul_eq_mul,db] at sum
  unfold linkSum
  omega

/-- If the support had sixteen vertices, it would be 8-regular with
exactly four common neighbours for each nonedge. Its triangle degree
sum would then be 448, which is not divisible by six. -/
theorem seventeen : 17 ≤ U.card := by
  by_contra! small
  have sm : U.card ≤ 16 := by omega
  have size : U.card = 16 := by have := D.sixteen; omega
  have eq : (∑ x ∈ U, linkSum E x) = ∑ x, linkSum E x := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp [linkSum,D.out x hx]
  rw [sum_congr (s₁ := U) rfl (fun _ hx => D.sum_vertex sm hx),
    sum_const,smul_eq_mul,size,sum_links_eq_six] at eq
  omega

end CoreLower.Support

theorem minimal_order17 (G E : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (_sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ F, F < E → HasHit F)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ x ∉ U, N E x = ∅) : 17 ≤ U.card := by
  have D : CoreLower.Support E U :=
    ⟨no,minimal,fun u h => ⟨(inside u h).1,(inside u h).2.trans (links_core G U u)⟩,out⟩
  exact D.seventeen

end E151Next
#print axioms E151Next.minimal_order17
