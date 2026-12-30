import High13OutsidePrune
import High13Swap23Defs

namespace E151Next.NearFlow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Global
open E151Next.Outside.Joint
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z : Fin n}

open E151Next.Outside.JointColumns
namespace Tight

private lemma inner_plus (K : CoreData G U) (x : Fin n) (hx : x ∈ U) :
    8 + bareCore G U x ≤ (N G x ∩ U).card := by
  have dis : Disjoint (links G U x) ((N G x ∩ U).filter (Bare G x)) := by
    apply Finset.disjoint_left.mpr
    intro v vl vb
    obtain ⟨w,hw,vw⟩ := (mem_filter.mp vl).2
    exact (mem_filter.mp vb).2.2 w (mem_filter.mp hw).2 vw
  have sub : links G U x ⊆ N G x ∩ U :=
    fun _ h => mem_inter.mpr ⟨links_sub G U x h,links_core G U x h⟩
  have h := card_le_card (union_subset sub (filter_subset (Bare G x) _))
  rw [card_union_of_disjoint dis] at h
  exact (Nat.add_le_add_right (K.eight x hx) _).trans h

private lemma bare_total (U C : Finset (Fin n)) {O : Finset (Fin n)} (os : O ⊆ U) :
    (∑ x ∈ O, (C.filter (Bare G x)).card) ≤ ∑ v ∈ C, bareCore G U v := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  rw [← card_filter]
  apply card_le_card
  intro x hx
  obtain ⟨xo,br⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1.symm,os xo⟩,bare_reverse G br⟩


private lemma bare_clean {x : Fin n} (hx : x ∈ sites G U z) :
    (bareLabels G U z).filter (Bare G x) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro h hg
  obtain ⟨hc,b⟩ := mem_filter.mp hg
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨h,hc,mem_filter.mpr
    ⟨mem_inter.mpr ⟨(memN G).mpr b.1.symm,site_core G hx⟩,bare_reverse G b⟩⟩)

private lemma row (hz : z ∉ U) {x : Fin n} (hx : x ∈ U \ N G z) :
    ((bareLabels G U z).filter (G.Adj x)).card + (if x ∈ active G U z then 1 else 0) ≤
      1 + ((bareLabels G U z).filter (Bare G x)).card +
      (if x ∈ sites G U z ∩ freeSet G z then 1 else 0) + (c G x z - 2) := by
  let C := bareLabels G U z
  have cs : C ⊆ N G z := (filter_subset _ _).trans inter_subset_left
  have le : (C.filter (G.Adj x)).card ≤ c G z x :=
    card_le_card (filter_subset_filter _ cs)
  rw [cc G x z]
  change (C.filter (G.Adj x)).card + _ ≤ 1 + (C.filter (Bare G x)).card + _ + _
  by_cases live : x ∈ active G U z
  · obtain ⟨m,h,ht,_,e⟩ := active_in G live
    have fr := Labels.slot_free_local G hz (active_sub G)
      (fun _ h => active_clean G h) ht
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨live,(mem_sdiff.mp m).2⟩,e⟩)
    have site : x ∈ sites G U z := by
      refine mem_sdiff.mpr ⟨hx,?_⟩
      intro xo
      obtain ⟨v,vc,xb⟩ := mem_biUnion.mp xo
      exact active_clean G live v (mem_filter.mp vc).1 (bare_reverse G (mem_filter.mp xb).2)
    have hc : c G z x = 1 := by unfold c; rw [e,card_singleton]
    rw [if_pos (mem_inter.mpr ⟨site,fr⟩),if_pos live]
    omega
  rw [if_neg live,add_zero]
  by_cases pos : 0 < (C.filter (Bare G x)).card
  · omega
  have clean (v : Fin n) (vc : v ∈ C) : ¬ Bare G x v :=
    fun b => pos (card_pos.mpr ⟨v,mem_filter.mpr ⟨vc,b⟩⟩)
  have site : x ∈ sites G U z := by
    refine mem_sdiff.mpr ⟨hx,?_⟩
    intro xo
    obtain ⟨v,vc,xb⟩ := mem_biUnion.mp xo
    exact clean v vc (bare_reverse G (mem_filter.mp xb).2)
  by_cases fr : x ∈ freeSet G z
  · rw [if_pos (mem_inter.mpr ⟨site,fr⟩)]
    omega
  have out : x ∈ outer G z := mem_filter.mpr ⟨mem_univ _,fun h => hz (h ▸ (mem_sdiff.mp hx).1),
    fun a => (mem_sdiff.mp hx).2 ((memN G).mpr a)⟩
  obtain ⟨q,hq,inc⟩ : ∃ q, G.IsBigMaximalClique q ∧ q ⊆ insert x (N G z) :=
    not_not.mp (fun no => fr (mem_filter.mpr ⟨out,no⟩))
  have xq : x ∈ q := by
    obtain ⟨w,wq,nzw⟩ := escapes_neighbor G z q hq
    have e := (mem_insert.mp (inc wq)).resolve_right (fun h => nzw ((memN G).mp h))
    exact e ▸ wq
  have posq : 0 < (q.erase x).card := by
    rw [card_erase_of_mem xq]
    have := hq.2
    omega
  obtain ⟨w,we⟩ := card_pos.mp posq
  obtain ⟨wx,wq⟩ := mem_erase.mp we
  have xw := hq.1.1 xq wq wx.symm
  have wc : w ∉ C := by
    intro hw
    apply clean w hw
    refine ⟨xw,?_⟩
    intro v xv wv
    obtain ⟨a,aq,nva⟩ := escapes_neighbor G v q hq
    have ax : a ≠ x := by rintro rfl; exact nva xv.symm
    have aw : a ≠ w := by rintro rfl; exact nva wv.symm
    have za := (memN G).mp ((mem_insert.mp (inc aq)).resolve_left ax)
    exact (mem_filter.mp hw).2.2 a za (hq.1.1 wq aq aw.symm)
  have big : (insert w (C.filter (G.Adj x))).card ≤ c G z x :=
    card_le_card (insert_subset (mem_filter.mpr ⟨(mem_insert.mp (inc wq)).resolve_left wx,xw⟩)
      (filter_subset_filter _ cs))
  rw [card_insert_of_notMem (fun h => wc (mem_filter.mp h).1)] at big
  omega

/-- Every live non-omitted core row needs at least one incidence
outside the bare labels. Tightness forces all other rows to see
only bare labels and at most one bare edge to those labels. -/
theorem rows (D : Data G U) (hz : z ∉ U) :
    8*(bareLabels G U z).card + (active G U z).card + (N G z ∩ U).card ≤
      U.card + (sites G U z ∩ freeSet G z).card + spill G U z ∧
    (8*(bareLabels G U z).card + (active G U z).card + (N G z ∩ U).card =
      U.card + (sites G U z ∩ freeSet G z).card + spill G U z →
      ∀ x ∈ U \ N G z, x ∉ active G U z →
        (x ∈ sites G U z ∩ freeSet G z ∨ 0 < ((bareLabels G U z).filter (Bare G x)).card) →
        (N G z).filter (G.Adj x) ⊆ bareLabels G U z ∧
        ((bareLabels G U z).filter (Bare G x)).card ≤ 1) := by
  let A := U \ N G z
  let C := bareLabels G U z
  let F := sites G U z ∩ freeSet G z
  let act := active G U z
  let b := fun x => (C.filter (Bare G x)).card
  let w := fun x => (C.filter (G.Adj x)).card
  let L := fun x => w x + if x ∈ act then 1 else 0
  let R := fun x => 1 + b x + (if x ∈ F then 1 else 0) + (c G x z - 2)
  have point : ∀ x ∈ A, L x ≤ R x := fun _ hx => row G hz hx
  have low (v : Fin n) (hv : v ∈ C) : 8 + bareCore G U v ≤ (A.filter (G.Adj v)).card := by
    refine (inner_plus G D.core v (mem_inter.mp (mem_filter.mp hv).1).2).trans
      (card_le_card ?_)
    intro u hu
    obtain ⟨vu,uU⟩ := mem_inter.mp hu
    have uv := (memN G).mp vu
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨uU,fun h =>
      (mem_filter.mp hv).2.2 u ((memN G).mp h) uv⟩,uv⟩
  have lows := sum_le_sum (s := C) low
  rw [sum_add_distrib,sum_const,smul_eq_mul] at lows
  have turn : (∑ v ∈ C, (A.filter (G.Adj v)).card) = ∑ x ∈ A, w x := by
    simp only [w,card_filter]
    rw [sum_comm]
    simp [G.adj_comm]
  rw [turn] at lows
  have bs : (∑ x ∈ A, b x) ≤ ∑ v ∈ C, bareCore G U v := bare_total G U C sdiff_subset
  have sizes : A.card + (N G z ∩ U).card = U.card := by
    rw [inter_comm]
    exact card_sdiff_add_card_inter U (N G z)
  have eqA : A.filter (fun x => x ∈ act) = act :=
    Finset.Subset.antisymm (fun _ h => (mem_filter.mp h).2)
      (fun _ h => mem_filter.mpr ⟨(active_in G h).1,h⟩)
  have eqF : A.filter (fun x => x ∈ F) = F :=
    Finset.Subset.antisymm (fun _ h => (mem_filter.mp h).2)
      (fun _ h => mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp h).1).1,h⟩)
  have left : (∑ x ∈ A, L x) = (∑ x ∈ A, w x) + act.card := by
    unfold L
    rw [sum_add_distrib,← card_filter,eqA]
  have right : (∑ x ∈ A, R x) = A.card + (∑ x ∈ A, b x) + F.card + spill G U z := by
    unfold R
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← card_filter,eqF,
      sum_const,smul_eq_mul,mul_one]
    rfl
  have add := sum_le_sum point
  change 8*C.card + act.card + _ ≤ U.card + F.card + _ ∧
    (8*C.card + act.card + _ = U.card + F.card + _ → _)
  refine ⟨by omega,?_⟩
  intro tight x hx na live
  have same : L x = R x := by
    by_contra neq
    have lt := sum_lt_sum point ⟨x,hx,lt_of_le_of_ne (point x hx) neq⟩
    omega
  change x ∉ act at na
  change x ∈ F ∨ 0 < b x at live
  have cs : C ⊆ N G z := (filter_subset _ _).trans inter_subset_left
  have le : w x ≤ c G z x := card_le_card (filter_subset_filter _ cs)
  unfold L R at same
  rw [if_neg na,cc G x z] at same
  have eq : w x = c G z x ∧ b x ≤ 1 := by
    by_cases xf : x ∈ F
    · rw [if_pos xf] at same
      omega
    have bp := live.resolve_left xf
    rw [if_neg xf] at same
    omega
  refine ⟨?_,eq.2⟩
  have ss : (C.filter (G.Adj x)) = (N G z).filter (G.Adj x) :=
    eq_of_subset_of_card_le (filter_subset_filter _ cs) eq.1.ge
  rw [← ss]
  exact filter_subset _ _

variable {a b h y : Fin n}


/-- Three free rows supported on three labels require each pair
to have a private label, since a maximal clique produced by adding
that pair cannot be extended by the third vertex. -/
private lemma private_pair (D : Data G U) (hd : (N G z).card = 11)
    (sz : (bareLabels G U z).card = 3)
    (fc : (sites G U z ∩ freeSet G z).card = 3)
    (all : ∀ x ∈ sites G U z ∩ freeSet G z,
      (N G z).filter (G.Adj x) ⊆ bareLabels G U z)
    (hh : h ∈ bareLabels G U z) :
    ∃ a ∈ freeSet G z, ∃ b ∈ freeSet G z, a ≠ b ∧ G.Adj a h ∧ G.Adj b h ∧
      ∀ s ∈ N G z, G.Adj a s → G.Adj b s → s = h := by
  let C := bareLabels G U z
  let F := sites G U z ∩ freeSet G z
  have pair {u v w : Fin n} (uf : u ∈ F) (vf : v ∈ F) (wf : w ∈ F)
      (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
      ∃ i ∈ C, G.Adj u i ∧ G.Adj v i ∧ ¬ G.Adj w i := by
    have f := (mem_inter.mp uf).2
    have g := (mem_inter.mp vf).2
    have k := (mem_inter.mp wf).2
    obtain ⟨q,hq,inc,uq,vq⟩ := free_clique G (d := 11) D.fail hd f g uv
    obtain ⟨s,sq,ns⟩ := escapes_neighbor G w q hq
    have su : s ≠ u := by rintro rfl; exact ns (free_adj G (d := 11) D.fail hd k f uw.symm)
    have sv : s ≠ v := by rintro rfl; exact ns (free_adj G (d := 11) D.fail hd k g vw.symm)
    have sn := (mem_insert.mp ((mem_insert.mp (inc sq)).resolve_left su)).resolve_left sv
    have us := hq.1.1 uq sq su.symm
    exact ⟨s,all u uf (mem_filter.mpr ⟨sn,us⟩),us,hq.1.1 vq sq sv.symm,ns⟩
  obtain ⟨x,v,w,xv,xw,vw,eq⟩ := card_eq_three.mp fc
  have xf : x ∈ F := by simp [F,eq]
  have vf : v ∈ F := by simp [F,eq]
  have wf : w ∈ F := by simp [F,eq]
  obtain ⟨i,ic,xi,vi,wi⟩ := pair xf vf wf xv xw vw
  obtain ⟨j,jc,xj,wj,vj⟩ := pair xf wf vf xw xv vw.symm
  obtain ⟨r,rc,vr,wr,xr⟩ := pair vf wf xf vw xv.symm xw.symm
  have ij : i ≠ j := fun e => vj (e ▸ vi)
  have ir : i ≠ r := fun e => xr (e ▸ xi)
  have jr : j ≠ r := fun e => xr (e ▸ xj)
  have ce : bareLabels G U z = {i,j,r} := by
    symm
    exact eq_of_subset_of_card_le
      (insert_subset ic (insert_subset jc (singleton_subset_iff.mpr rc))) (by simp [sz,ij,ir,jr])
  have which {s : Fin n} (sn : s ∈ N G z) {p : Fin n} (pf : p ∈ F) (ps : G.Adj p s) :
      s = i ∨ s = j ∨ s = r := by
    have e := all p pf (mem_filter.mpr ⟨sn,ps⟩)
    rwa [ce,mem_insert,mem_insert,mem_singleton] at e
  rw [ce,mem_insert,mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl|rfl
  · refine ⟨x,(mem_inter.mp xf).2,v,(mem_inter.mp vf).2,xv,xi,vi,?_⟩
    intro s sn xs vs
    rcases which sn xf xs with e|e|e
    · exact e
    · exact (vj (e ▸ vs)).elim
    exact (xr (e ▸ xs)).elim
  · refine ⟨x,(mem_inter.mp xf).2,w,(mem_inter.mp wf).2,xw,xj,wj,?_⟩
    intro s sn xs ws
    rcases which sn xf xs with e|e|e
    · exact (wi (e ▸ ws)).elim
    · exact e
    exact (xr (e ▸ xs)).elim
  refine ⟨v,(mem_inter.mp vf).2,w,(mem_inter.mp wf).2,vw,vr,wr,?_⟩
  intro s sn vs ws
  rcases which sn vf vs with e|e|e
  · exact (wi (e ▸ ws)).elim
  · exact (vj (e ▸ vs)).elim
  exact e

private lemma no_sole (D : Data G U) (hd : (N G z).card = 11)
    (af : a ∈ freeSet G z) (bf : b ∈ freeSet G z) (ab : a ≠ b)
    (ah : G.Adj a h) (bh : G.Adj b h)
    (unique : ∀ s ∈ N G z, G.Adj a s → G.Adj b s → s = h)
    (hn : h ∈ N G z)
    (out : ∀ v ∈ N G z ∩ U, Bare G z v)
    (yu : y ∈ U) (yn : y ∉ N G z)
    (only : (N G z).filter (G.Adj y) ⊆ bareLabels G U z)
    (bare : Bare G y h)
    (one : ((bareLabels G U z).filter (Bare G y)).card ≤ 1) : False := by
  let R := (N G z).erase h
  have hc := only (mem_filter.mpr ⟨hn,bare.1⟩)
  have just : (bareLabels G U z).filter (Bare G y) = {h} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨hc,bare⟩))
      (by simpa using one)
  have bl : Block G U R {y} := by
    refine ⟨singleton_subset_iff.mpr yu,?_,?_,?_,?_,neighbourhood G (erase_subset _ _)⟩
    · intro u hu x hx br
      obtain rfl := mem_singleton.mp hu
      have xb := mem_filter.mpr ⟨only (mem_filter.mpr
        ⟨mem_of_mem_erase (mem_inter.mp hx).1,br.1⟩),br⟩
      rw [just,mem_singleton] at xb
      exact (mem_erase.mp (mem_inter.mp hx).1).1 xb
    · intro x hx v hv xv
      exact (out x (mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hx).1,
        (mem_inter.mp hx).2⟩)).2 v ((memN G).mp (mem_of_mem_erase (mem_inter.mp hv).1)) xv
    · intro x hx v hv xv
      exact xv.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hv).symm)
    intro x hx v hv xv
    obtain rfl := mem_singleton.mp hx
    exact (mem_inter.mp (mem_filter.mp (only (mem_filter.mpr
      ⟨mem_of_mem_erase hv,xv⟩))).1).2
  have an : a ∉ R := fun e => (mem_filter.mp (mem_filter.mp af).1).2.2
    ((memN G).mp (mem_of_mem_erase e))
  have bn : b ∉ R := fun e => (mem_filter.mp (mem_filter.mp bf).1).2.2
    ((memN G).mp (mem_of_mem_erase e))
  have ay : a ≠ y := by
    rintro rfl
    exact bare.2 b (free_adj G (d := 11) D.fail hd af bf ab) bh.symm
  have by' : b ≠ y := by
    rintro rfl
    exact bare.2 a (free_adj G (d := 11) D.fail hd bf af ab.symm) ah.symm
  have big : 13 ≤ (insert a (insert b ({y} ∪ R))).card := by
    have ao : a ∉ insert b ({y} ∪ R) := by simp [an,ab,ay]
    have bo : b ∉ {y} ∪ R := by simp [bn,by']
    have dj : Disjoint ({y} : Finset (Fin n)) R :=
      disjoint_singleton_left.mpr (fun e => yn (mem_of_mem_erase e))
    rw [card_insert_of_notMem ao,card_insert_of_notMem bo,card_union_of_disjoint dj,
        card_singleton]
    simp [R,card_erase_of_mem hn,hd]
  obtain ⟨q,hq,inc⟩ := large_set G (d := 12) D.fail _ big
  by_cases yq : y ∈ q
  · have aq : a ∉ q := fun a' => bare.2 a (hq.1.1 yq a' ay.symm) ah.symm
    have bq : b ∉ q := fun b' => bare.2 b (hq.1.1 yq b' by'.symm) bh.symm
    apply block_safe G bl q hq
    intro v vq
    exact (mem_insert.mp ((mem_insert.mp (inc vq)).resolve_left
      (fun e => aq (e ▸ vq)))).resolve_left (fun e => bq (e ▸ vq))
  have rest {v : Fin n} (vq : v ∈ q) (va : v ≠ a) (vb : v ≠ b) : v ∈ R :=
    (mem_union.mp ((mem_insert.mp ((mem_insert.mp (inc vq)).resolve_left va)).resolve_left
      vb)).resolve_left (fun e => yq (mem_singleton.mp e ▸ vq))
  have aq : a ∈ q := by
    by_contra m
    apply (mem_filter.mp bf).2
    refine ⟨q,hq,?_⟩
    intro v vq
    by_cases vb : v = b
    · exact mem_insert.mpr (.inl vb)
    exact mem_insert_of_mem (mem_of_mem_erase (rest vq (fun e => m (e ▸ vq)) vb))
  have bq : b ∈ q := by
    by_contra m
    apply (mem_filter.mp af).2
    refine ⟨q,hq,?_⟩
    intro v vq
    by_cases va : v = a
    · exact mem_insert.mpr (.inl va)
    exact mem_insert_of_mem (mem_of_mem_erase (rest vq va (fun e => m (e ▸ vq))))
  obtain ⟨v,vq,nhv⟩ := escapes_neighbor G h q hq
  have va : v ≠ a := by rintro rfl; exact nhv ah.symm
  have vb : v ≠ b := by rintro rfl; exact nhv bh.symm
  have vr := rest vq va vb
  exact (mem_erase.mp vr).1 (unique v (mem_of_mem_erase vr)
    (hq.1.1 aq vq va.symm) (hq.1.1 bq vq vb.symm))


/-- The low-spill case left by the row estimate forces one omitted
row and three free rows, and the corresponding swap is impossible. -/
theorem no_tight (D : Data G U) (hm : U.card = 23) (hz : z ∉ U)
    (hd : (N G z).card = 11) (three : (N G z ∩ U).card = 3)
    (p : cross G U z = 0) (s : (active G U z).card = 0)
    (e : spill G U z = 1) (fc : (sites G U z ∩ freeSet G z).card = 3) : False := by
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  have out (v : Fin n) (hv : v ∈ N G z ∩ U) : Bare G z v := by
    by_contra no
    have pos : 0 < cross G U z := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,no⟩⟩
    omega
  have tight := (rows G D hz).2 (by omega)
  have na (x : Fin n) : x ∉ active G U z := fun h => by
    have := card_pos.mpr (show (active G U z).Nonempty from ⟨x,h⟩)
    omega
  have all (x : Fin n) (hx : x ∈ sites G U z ∩ freeSet G z) :
      (N G z).filter (G.Adj x) ⊆ bareLabels G U z :=
    (tight x (mem_sdiff.mp (mem_inter.mp hx).1).1 (na x) (.inl hx)).1
  have empty (v : Fin n) (hv : v ∈ bareLabels G U z) : bareCore G U v = 0 := by
    by_contra! ne
    obtain ⟨y,byv⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    obtain ⟨yuv,br⟩ := mem_filter.mp byv
    have yu := (mem_inter.mp yuv).2
    have vn := (mem_inter.mp (mem_filter.mp hv).1).1
    have yn : y ∉ N G z := fun h => (mem_filter.mp hv).2.2 y ((memN G).mp h) br.1
    have pos : 0 < ((bareLabels G U z).filter (Bare G y)).card :=
      card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,bare_reverse G br⟩⟩
    obtain ⟨only,one⟩ := tight y (mem_sdiff.mpr ⟨yu,yn⟩) (na y) (.inr pos)
    obtain ⟨a,af,b,bf,ab,av,bv,uniq⟩ := private_pair G D hd (by omega) fc all hv
    exact no_sole G D hd af bf ab av bv uniq vn out yu yn only (bare_reverse G br) one
  have rev := Outside.live_bound G (d := 12) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq,hd] at rev
  have sc := columns_card G U z
  have cost := card_sdiff_add_card_inter (sites G U z) (freeSet G z)
  have h := active_pressure G (z := z) D.core
    (allowance := 2*(columns G U z).card + 2*(sites G U z ∩ freeSet G z).card) (by omega)
  rw [sum_eq_zero empty] at h
  omega

end Tight
end E151Next.NearFlow
#print axioms E151Next.NearFlow.Tight.no_tight
namespace E151Next.NearFlow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Global
open E151Next.Outside.Joint
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z : Fin n}



private lemma pool_free4 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (one : (active G U z).Nonempty) : (freeSet G z).card ≤ 2 := by
  obtain ⟨u,hu⟩ := one
  obtain ⟨m,h,ht,_,e⟩ := active_in G hu
  have fr := Labels.slot_free_local G hz (active_sub G)
    (fun _ h => active_clean G h) ht
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,(mem_sdiff.mp m).2⟩,e⟩)
  have sp := free_sperner G (d := 11) D.fail hd fr
  have hc : c G z u = 1 := by unfold c; rw [e,card_singleton]
  rw [hc] at sp
  simpa using sp

private lemma free_size4 (D : Data G U) (hd : (N G z).card = 11) :
    2*(sites G U z ∩ freeSet G z).card ≤ 6 + spill G U z := by
  let F := sites G U z ∩ freeSet G z
  have bound : (∑ u ∈ F, (4 - c G z u)) ≤ 6 :=
    (sum_le_sum_of_subset inter_subset_right).trans (free_loss G (d := 11) D.fail D.diam hd)
  have e : (∑ u ∈ F, (c G u z - 2)) ≤ spill G U z :=
    sum_le_sum_of_subset (inter_subset_left.trans sdiff_subset)
  have range := sum_le_sum (s := F) (f := fun _ => (2 : ℕ))
    (g := fun u => (4 - c G z u) + (c G u z - 2)) (fun u _ => by rw [cc G u z]; omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib,Nat.mul_comm _ 2] at range
  exact range.trans (add_le_add bound e)


private lemma one23 (D : Data G U) (hm : U.card = 23) (hz : z ∉ U)
    (hd : (N G z).card = 11) :
    4*(active G U z).card + 18*(N G z ∩ U).card ≤
      24 + 8*(N G z ∩ U).card + (∑ u ∈ active G U z, price23 G U z u) +
      4*spill G U z + (12*cross G U z + 4*(∑ h ∈ N G z ∩ U, (bareCore G U h - 1))) +
      4*contacts G U z := by
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  have hi := active_one G D hz hd
  have p : cross G U z ≤ contacts G U z := by
    let B := (N G z ∩ U).filter (fun x => ¬ Bare G z x)
    have bound (x : Fin n) (hx : x ∈ B) : 1 ≤ c G x z := by
      obtain ⟨xu,no⟩ := mem_filter.mp hx
      have zx := (memN G).mp (mem_inter.mp xu).1
      by_contra! e
      apply no
      refine ⟨zx,?_⟩
      intro y zy xy
      exact Nat.not_le_of_lt e (card_pos.mpr ⟨y,mem_filter.mpr ⟨(memN G).mpr xy,zy⟩⟩)
    have le := sum_le_sum (s := B) (f := fun _ => (1:ℕ)) bound
    rw [sum_const,smul_eq_mul,mul_one] at le
    exact le.trans (sum_le_sum_of_subset (filter_subset _ _))
  by_cases few : (N G z ∩ U).card ≤ 2
  · by_contra! fail
    have risk : Risk G U z := by
      refine ⟨hd,by omega,by omega,by omega,by omega,?_⟩
      intro h hh
      have := single_le_sum (f := fun x => bareCore G U x - 1) (fun _ _ => Nat.zero_le _) hh
      omega
    have eq : (∑ u ∈ active G U z, price23 G U z u) =
        ∑ u ∈ active G U z, alpha61 G U u := by simp [price23,risk]
    have old := active_one_four G D hz hd
    omega
  have more : 3 ≤ (bareLabels G U z).card ∨ (bareLabels G U z).card ≤ 2 := by omega
  rcases more with many|small
  swap
  · omega
  have row := (Tight.rows G D hz).1
  by_cases empty : (active G U z).card = 0
  · have f := free_size4 G D hd
    by_contra! fail
    exact Tight.no_tight G D hm hz hd (by omega) (by omega) empty (by omega) (by omega)
  have fr := (show (sites G U z ∩ freeSet G z).card ≤ (freeSet G z).card
    from card_le_card inter_subset_right).trans
      (pool_free4 G D hz hd (card_pos.mp (by omega)))
  omega

theorem active_high23 (D : Data G U) (hm : U.card = 23) (hz : z ∉ U)
    (hd : 11 ≤ (N G z).card) :
    4*(active G U z).card + 18*(N G z ∩ U).card ≤
      24 + rate61 G z * (N G z ∩ U).card + (∑ u ∈ active G U z, price23 G U z u) +
      4*spill G U z + tariffPlus G U z +
      4*(contacts G U z - (if (N G z).card = 12 then cross G U z else 0)) := by
  unfold rate61 tariffPlus
  have lim := D.degree z
  rcases (show (N G z).card = 11 ∨ (N G z).card = 12 by omega) with d|d
  · simpa [d] using one23 G D hm hz d
  have h := Pruned.full23 G D hm hz d
  simp only [d,show (12:ℕ) ≠ 7 by decide, if_false, if_true, show 11 ≤ (12:ℕ) by decide]
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.active_high23
