import High14BranchMass
import High14Upper74WideMatching

namespace E151Next.Frontier14.Slope.Bend
open E151Next.NearFlow (bareCore cross spill rough)
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.Outside.JointColumns (block_safe)
open E151Next.NearFlow.Press22 (spokes spokes_ind spokes_link)
open scoped Classical
open E151Next.Frontier14.Slope.Clean
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b w v x y : Fin n}

/-- The exceptional vertex outside the retained support is bare towards
the first label and has one other neighbour in the old neighbourhood. -/
structure Rules (U : Finset (Fin n)) (z h k a b : Fin n) : Prop
    extends Setup G U z h k a b where
  clean : ∀ y ∈ U, ¬ Bare G a y
  bu : b ∉ U
  ab : a ≠ b
  bh : Bare G b h
  bk : G.Adj b k
  both : (N G z).filter (G.Adj b) = {h,k}
  good : ¬ Bare G b k

namespace Rules
variable {G} (T : Rules G U z h k a b)
include T

lemma bn : b ∉ N G z :=
  fun m => (T.out h T.hmem).2 b ((memN G).mp m) T.bh.1.symm

lemma ha : G.Adj a h := slot_adj G T.ax

lemma no_ab : ¬ G.Adj b a := fun e => T.bh.2 a e T.ha.symm

lemma only {x : Fin n} (xr : x ∈ (N G z).erase h) (bx : G.Adj b x) : x = k := by
  have xm := mem_filter.mpr ⟨mem_of_mem_erase xr,bx⟩
  rw [T.both,mem_insert,mem_singleton] at xm
  exact xm.resolve_left (mem_erase.mp xr).1

lemma miss (hx : x ∈ pile G U a b h k w) : x ≠ a ∧ x ≠ b := by
  have go : ∀ u, x ∈ col G U a b u w → x ≠ a ∧ x ≠ b := by
    intro u h
    have ne := (mem_sdiff.mp (mem_filter.mp h).1).2
    simpa only [mem_insert,mem_singleton,not_or] using ne
  exact (mem_union.mp hx).elim (go h) (go k)


lemma gain_h (hw : w ∈ N G z \ U) (sz : (pile G U a b h k w).card = 2) :
    ∃ x ∈ col G U a b h w, G.Adj a x ∧ ∀ y, G.Adj y a → G.Adj y h → ¬ G.Adj y x := by
  have sp : (pile G U a b h k w).card = (col G U a b h w).card + (col G U a b k w).card :=
    card_union_of_disjoint (T.disjoint_cols hw)
  have c := T.column hw
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < ((winners G U a b h k).filter (G.Adj w)).card by omega)
  obtain ⟨xm,wx⟩ := mem_filter.mp m
  obtain ⟨r,pr⟩ := mem_filter.mp xm
  have xu : x ∈ U := by
    rcases mem_union.mp r with t|t <;> exact (mem_inter.mp (mem_sdiff.mp t).1).2
  obtain ⟨hx,ax,alone⟩ := pr.resolve_left
    (T.clean x xu)
  have first := (mem_union.mp r).resolve_right fun rk => T.k_misses hw (mem_filter.mpr ⟨rk,wx⟩) hx
  exact ⟨x,mem_filter.mpr ⟨first,wx⟩,ax,alone⟩


lemma gain_k (hw : w ∈ N G z \ U) (sz : (pile G U a b h k w).card = 2) :
    ∃ y ∈ col G U a b k w, G.Adj b y ∧ ∀ v, G.Adj v b → G.Adj v k → ¬ G.Adj v y := by
  let P := pile G U a b h k w
  let R := ((N G z).erase w).erase h
  have rs : R ⊆ (N G z).erase w := erase_subset _ _
  have rt : R ⊆ (N G z).erase h :=
    fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_of_mem_erase (rs hx)⟩
  have dis : Disjoint P R := Finset.disjoint_left.mpr fun _ p r =>
    (mem_sdiff.mp (T.combined hw p).1).2 (mem_of_mem_erase (rs r))
  have hw' : h ∈ (N G z).erase w := mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp hw).2 (e ▸ (mem_inter.mp T.hmem).2),(mem_inter.mp T.hmem).1⟩
  have an : a ∉ N G z := (mem_sdiff.mp (mem_filter.mp T.ax).1).2
  have ina : a ∉ P ∪ R := fun m =>
    (mem_union.mp m).elim (fun p => (T.miss p).1 rfl) (fun r => an (mem_of_mem_erase (rs r)))
  have inb : b ∉ insert a (P ∪ R) := by
    intro mb
    rcases mem_insert.mp mb with e|m
    · exact T.ab e.symm
    exact (mem_union.mp m).elim (fun p => (T.miss p).2 rfl) (fun r => T.bn (mem_of_mem_erase (rs r)))
  have huge : 14 ≤ (insert b (insert a (P ∪ R))).card := by
    rw [card_insert_of_notMem inb,card_insert_of_notMem ina,card_union_of_disjoint dis]
    unfold P R
    rw [sz,card_erase_of_mem hw',card_erase_of_mem (mem_sdiff.mp hw).1,T.hd]
  obtain ⟨q,hq,sub⟩ := large_set G (d := 13) T.bad _ huge
  have bq : b ∈ q := by
    by_contra nb
    have aq : a ∈ q := by
      by_contra na
      apply block_safe G (T.block hw) q hq
      intro i iq
      have im := (mem_insert.mp ((mem_insert.mp (sub iq)).resolve_left
        (fun e => nb (e ▸ iq)))).resolve_left (fun e => na (e ▸ iq))
      exact (mem_union.mp im).elim (mem_union_left _) (fun r => mem_union_right _ (rs r))
    have other {i : Fin n} (iq : i ∈ q) (ia : i ≠ a) : i ∈ P := by
      have im := (mem_insert.mp ((mem_insert.mp (sub iq)).resolve_left
        (fun e => nb (e ▸ iq)))).resolve_left ia
      exact (mem_union.mp im).resolve_right (fun ir => (mem_erase.mp ir).1
        (slot_own G T.ax (mem_of_mem_erase (rs ir)) (hq.1.1 aq iq ia.symm)))
    obtain ⟨i,im⟩ := card_pos.mp (show 0 < (q.erase a).card by
      rw [card_erase_of_mem aq];have := hq.2;omega)
    obtain ⟨ia,iq⟩ := mem_erase.mp im
    have ip := other iq ia
    obtain ⟨j,jq,ja,ji⟩ := extra_vertex G hq aq iq ia.symm
      (T.clean i (mem_sdiff.mp (T.combined hw ip).1).1)
    exact (T.block hw).left j (other jq ja) i ip (hq.1.1 jq iq ji)
  have whereis {x : Fin n} (xq : x ∈ q) (xb : x ≠ b) : x ∈ P ∨ x = k := by
    rcases mem_insert.mp ((mem_insert.mp (sub xq)).resolve_left xb) with e|m
    · exact (T.no_ab (e ▸ hq.1.1 bq xq xb.symm)).elim
    exact (mem_union.mp m).imp_right fun xr => T.only (rt xr) (hq.1.1 bq xq xb.symm)
  obtain ⟨y,yq,yp⟩ : ∃ y ∈ q, y ∈ P := by
    by_contra! no
    obtain ⟨i,im⟩ := card_pos.mp (show 0 < (q.erase b).card by
      rw [card_erase_of_mem bq];have := hq.2;omega)
    obtain ⟨ib,iq⟩ := mem_erase.mp im
    have ik := (whereis iq ib).resolve_left (no _ iq)
    subst i
    obtain ⟨j,jq,jb,jk⟩ := extra_vertex G hq bq iq ib.symm T.good
    exact jk ((whereis jq jb).resolve_left (no _ jq))
  have yb := (T.miss yp).2
  have by' := hq.1.1 bq yq yb.symm
  have yc : y ∈ col G U a b k w := by
    apply (mem_union.mp yp).resolve_left
    intro yh
    have hy := (memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp yh).1).1).1
    exact T.bh.2 y by' hy
  refine ⟨y,yc,by',?_⟩
  intro t tb tk ty
  obtain ⟨i,iq,ni⟩ := escapes_neighbor G t q hq
  by_cases ib : i = b
  · exact ni (ib.symm ▸ tb)
  by_cases iy : i = y
  · exact ni (iy.symm ▸ ty)
  have ik := (whereis iq ib).resolve_left (fun ip => (T.block hw).left i ip y yp (hq.1.1 iq yq iy))
  exact ni (ik.symm ▸ tk)

lemma tagged (hw : w ∈ N G z \ U) (sz : (pile G U a b h k w).card = 2)
    (px : x ∈ pile G U a b h k w) :
    ∃ t, tag G a b h k x t ∧ ∀ u ∈ (N G z).erase w, G.Adj x u → u = t := by
  obtain ⟨i,ih,ai,ph⟩ := T.gain_h hw sz
  obtain ⟨j,jk,bj,pk⟩ := T.gain_k hw sz
  have ne : i ≠ j := fun e => Finset.disjoint_left.mp (T.disjoint_cols hw) ih (e.symm ▸ jk)
  have pair : ({i,j} : Finset (Fin n)) = pile G U a b h k w :=
    eq_of_subset_of_card_le (insert_subset (mem_union_left _ ih)
      (singleton_subset_iff.mpr (mem_union_right _ jk))) (by rw [sz,card_pair ne])
  rw [← pair,mem_insert,mem_singleton] at px
  rcases px with rfl|rfl
  · exact ⟨h,⟨Or.inl rfl,(memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp ih).1).1).1,
      fun _ => ⟨ai,ph⟩,fun e => (T.hk e).elim⟩,(T.col_fact T.hmem hw ih).2.2⟩
  exact ⟨k,⟨Or.inr rfl,(memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp jk).1).1).1,
    fun e => (T.hk e.symm).elim,fun _ => ⟨bj,pk⟩⟩,(T.col_fact T.kmem hw jk).2.2⟩



end Rules
end E151Next.Frontier14.Slope.Bend
#print axioms E151Next.Frontier14.Slope.Bend.Rules.tagged
