import High13Flex22
namespace E151Next.Outside.Flexible
open E151Next.Outside.JointColumns
open SimpleGraph Finset E151Bounded HighSwap Labels OMA.R_Erdos151_erdos_151_R3
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z a b h k w x v : Fin n}

namespace Setup
variable {G} (D : Setup G U z h k a b) (bs : b ∈ slot G U z h) (ab : a ≠ b)
include D bs ab

/-- Remove both the shared label and one exterior witness.
The selected rows and the remaining neighbourhood cannot interact. -/
lemma only_one (hw : w ∈ N G z \ U) : (col G U a b h w).card ≤ 1 := by
  let C := col G U a b h w
  let P := insert a (insert b C)
  let R := ((N G z).erase w).erase h
  have hm := D.hmem
  have pos : h ∈ (N G z).erase w := mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp hw).2 (e ▸ (mem_inter.mp hm).2),(mem_inter.mp hm).1⟩
  have nr : R.card = 9 := by
    unfold R
    rw [card_erase_of_mem pos,card_erase_of_mem (mem_sdiff.mp hw).1,D.hd]
  have ps (x : Fin n) (hx : x ∈ P) :
      x ∉ N G z ∧ G.Adj h x ∧ ∀ y ∈ (N G z).erase w, G.Adj x y → y = h := by
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨(mem_sdiff.mp (mem_filter.mp D.ax).1).2,(slot_adj G D.ax).symm,
        fun _ hy => slot_own G D.ax (mem_of_mem_erase hy)⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨(mem_sdiff.mp (mem_filter.mp bs).1).2,(slot_adj G bs).symm,
        fun _ hy => slot_own G bs (mem_of_mem_erase hy)⟩
    have info := D.col_fact hm hw hx
    exact ⟨(mem_sdiff.mp info.1).2,
      (memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).1,info.2.2⟩
  have dis : Disjoint P R := Finset.disjoint_left.mpr fun x xp xr =>
    (ps x xp).1 (mem_of_mem_erase (mem_of_mem_erase xr))
  have rs : R ⊆ N G z := (erase_subset _ _).trans (erase_subset _ _)
  have ac : a ∉ C := fun hx => (mem_sdiff.mp (mem_filter.mp hx).1).2 (by simp)
  have bc : b ∉ C := fun hx => (mem_sdiff.mp (mem_filter.mp hx).1).2 (by simp)
  have size : (P ∪ R).card = C.card + 11 := by
    rw [card_union_of_disjoint dis,nr]
    unfold P
    rw [card_insert_of_notMem (by simp [ab,ac]),card_insert_of_notMem bc]
  by_contra! many
  obtain ⟨q,hq,inc⟩ := large_set G (d := 12) D.bad (P ∪ R) (by unfold C at size; omega)
  obtain ⟨x,xq,zx⟩ := escapes_neighbor G z q hq
  obtain ⟨y,yq,hy⟩ := escapes_neighbor G h q hq
  have xp := (mem_union.mp (inc xq)).resolve_right fun xr => zx ((memN G).mp (rs xr))
  have yr := (mem_union.mp (inc yq)).resolve_left fun yp => hy (ps y yp).2.1
  have ne : x ≠ y := fun e => (ps x xp).1 (e.symm ▸ rs yr)
  exact (mem_erase.mp yr).1 ((ps x xp).2.2 y (mem_erase.mp yr).2 (hq.1.1 xq yq ne))

noncomputable def debits (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (a b h k : Fin n) :=
  (rows G U a b h ∪ rows G U a b k).filter (fun x => Bare G a x ∨ Bare G b x)

lemma costly_column (hw : w ∈ N G z \ U) :
    (col G U a b h w).card + (col G U a b k w).card ≤
      1 + ((debits G U a b h k).filter (G.Adj w)).card := by
  let P := col G U a b h w ∪ col G U a b k w
  let R := (N G z).erase w
  have bw : Block G U R P := D.block hw
  have dis : Disjoint P R := Finset.disjoint_left.mpr (fun x hx hr =>
    (mem_sdiff.mp (D.combined hw hx).1).2 (mem_of_mem_erase hr))
  have sr : R.card = 10 := by
    rw [show R = (N G z).erase w from rfl,card_erase_of_mem (mem_sdiff.mp hw).1,D.hd]
  have sp : P.card = (col G U a b h w).card + (col G U a b k w).card :=
    card_union_of_disjoint (D.disjoint_cols hw)
  have joint : (P ∪ R).card = P.card + 10 := by rw [card_union_of_disjoint dis,sr]
  have cap : P.card ≤ 2 := by
    by_contra! big
    obtain ⟨q,hq,inc⟩ := large_set G (d := 12) D.bad (P ∪ R) (by omega)
    exact block_safe G bw q hq inc
  by_contra! bad
  have no : ((debits G U a b h k).filter (G.Adj w)).card = 0 := by omega
  have swap : Setup G U z h k b a := ⟨D.bad,D.zo,D.low,D.hd,D.pair,D.hk,D.out,bs,
    fun x hx xf => (D.cover x hx xf).symm,D.cap⟩
  have left := D.column hw
  have right := swap.column hw
  simp only [col,rows,winners,pair_comm b a] at right
  change (col G U a b h w).card + (col G U a b k w).card ≤ 1 +
    (((rows G U a b h ∪ rows G U a b k).filter (prize G b h)).filter (G.Adj w)).card at right
  have claim (u : Fin n) (opt : u = a ∨ u = b)
      (many : 0 < (((rows G U a b h ∪ rows G U a b k).filter (prize G u h)).filter (G.Adj w)).card) :
      ∃ x ∈ col G U a b h w, G.Adj u x ∧ ∀ y, G.Adj y u → G.Adj y h → ¬ G.Adj y x := by
    obtain ⟨x,xm⟩ := card_pos.mp many
    obtain ⟨xr,wx⟩ := mem_filter.mp xm
    obtain ⟨r,pr⟩ := mem_filter.mp xr
    rcases pr with bare|⟨hxx,ux,priv⟩
    · have hit : Bare G a x ∨ Bare G b x := by
        rcases opt with rfl|rfl
        · exact .inl bare
        exact .inr bare
      have pos : 0 < ((debits G U a b h k).filter (G.Adj w)).card :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨r,hit⟩,wx⟩⟩
      omega
    have rh := (mem_union.mp r).resolve_right fun rk => D.k_misses hw (mem_filter.mpr ⟨rk,wx⟩) hxx
    exact ⟨x,mem_filter.mpr ⟨rh,wx⟩,ux,priv⟩
  unfold winners at left
  obtain ⟨x,cx,_,ex⟩ := claim a (Or.inl rfl) (by omega)
  obtain ⟨y,cy,byx,_⟩ := claim b (Or.inr rfl) (by omega)
  obtain rfl := card_le_one.mp (D.only_one bs ab hw) x cx y cy
  have ba := (free_adj G (d := 11) D.bad D.hd D.afree swap.afree ab).symm
  exact ex b ba (slot_adj G bs) byx

theorem double_tally :
    (rows G U a b h).card + (rows G U a b k).card ≤ 9 + (debits G U a b h k).card := by
  let F := debits G U a b h k
  let W := N G z \ U
  have each (x : Fin n) (hx : x ∈ F) : (W.filter (G.Adj x)).card ≤ 1 := by
    have r : ∃ v ∈ N G z ∩ U, x ∈ rows G U a b v := by
      rcases mem_union.mp (mem_filter.mp hx).1 with l|r
      · exact ⟨h,D.hmem,l⟩
      exact ⟨k,D.kmem,r⟩
    obtain ⟨v,hv,xv⟩ := r
    obtain ⟨w,hw,_,eq⟩ := (D.reach hv xv).2
    apply card_le_one.mpr
    have only (u : Fin n) (hu : u ∈ W.filter (G.Adj x)) : u = w := by
      obtain ⟨um,xu⟩ := mem_filter.mp hu
      have m := mem_filter.mpr ⟨(mem_sdiff.mp um).1,xu⟩
      rw [eq,mem_insert,mem_singleton] at m
      exact m.resolve_left fun e => (mem_sdiff.mp um).2 (e.symm ▸ (mem_inter.mp hv).2)
    exact fun u hu y hy => (only u hu).trans (only y hy).symm
  have flip : (∑ w ∈ W, (F.filter (G.Adj w)).card) = ∑ x ∈ F, (W.filter (G.Adj x)).card := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.adj_comm]
  have sz : W.card = 9 := by
    unfold W
    rw [card_sdiff,D.hd,inter_comm U,D.pair]
    simp [D.hk]
  have pay := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one] at pay
  have cols := sum_le_sum (s := W) (fun _ hw => D.costly_column bs ab hw)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sz] at cols
  have first := D.row_bound D.hmem
  have second := D.row_bound D.kmem
  unfold F W at flip
  unfold F W at pay
  unfold W at cols
  omega


end Setup
end E151Next.Outside.Flexible
#print axioms E151Next.Outside.Flexible.Setup.double_tally
