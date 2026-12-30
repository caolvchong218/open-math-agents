import High13OutsideTenCore
namespace E151Next.Outside.Labels.Ten
open E151Next.NearFlow E151Next.Outside.Counting E151Next.Outside.Joint
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U R : Finset (Fin n)}
    {z a b h k w x y : Fin n}

private lemma pair_safe_on (r : R ⊆ N G z)
    (hk : h ≠ k) (xy : x ≠ y) (nb : ¬ Bare G x y)
    (first : ∀ v ∈ R, G.Adj x v → v = h ∧ ¬ Bare G x v)
    (second : ∀ v ∈ R, G.Adj y v → v = k ∧ ¬ Bare G y v) :
    Safe G (insert x (insert y R)) := by
  intro q mq inc
  have rest {u : Fin n} (uq : u ∈ q) (ux : u ≠ x) (uy : u ≠ y) : u ∈ R :=
    (mem_insert.mp ((mem_insert.mp (inc uq)).resolve_left ux)).resolve_left uy
  have both : ¬ (x ∈ q ∧ y ∈ q) := by
    rintro ⟨xq,yq⟩
    obtain ⟨v,vq,vx,vy⟩ := extra_vertex G mq xq yq xy nb
    have vr := rest vq vx vy
    exact hk ((first v vr (mq.1.1 xq vq vx.symm)).1.symm.trans
      (second v vr (mq.1.1 yq vq vy.symm)).1)
  have solo {u v : Fin n} (uq : u ∈ q)
      (other : ∀ a ∈ q, a ≠ u → a ∈ R)
      (only : ∀ a ∈ R, G.Adj u a → a = v ∧ ¬ Bare G u a) : False := by
    have pos : 0 < (q.erase u).card := by
      rw [card_erase_of_mem uq]
      have := mq.2
      omega
    obtain ⟨a,ae⟩ := card_pos.mp pos
    obtain ⟨au,aq⟩ := mem_erase.mp ae
    obtain ⟨av,clean⟩ := only a (other a aq au) (mq.1.1 uq aq au.symm)
    obtain ⟨b,bq,bu,ba⟩ := extra_vertex G mq uq aq au.symm clean
    exact ba ((only b (other b bq bu) (mq.1.1 uq bq bu.symm)).1.trans av.symm)
  obtain ⟨v,vq,zv⟩ := escapes_neighbor G z q mq
  rcases mem_insert.mp (inc vq) with e|p
  · have xq : x ∈ q := e ▸ vq
    exact solo xq (fun a aq ax => rest aq ax (fun ay => both ⟨xq,ay ▸ aq⟩)) first
  rcases mem_insert.mp p with e|p
  · have yq : y ∈ q := e ▸ vq
    exact solo yq (fun a aq ay => rest aq (fun ax => both ⟨ax ▸ aq,yq⟩) ay) second
  exact zv ((memN G).mp (r p))

noncomputable def occupied (U : Finset (Fin n)) (z h : Fin n) :=
  (N G z \ U).filter fun w => ∃ x ∈ N G h ∩ U, G.Adj x w

namespace Setup
variable {G} (T : Setup G U z)
include T

private lemma reach (hh : h ∈ N G z ∩ U)
    (xu : x ∈ U) (xh : G.Adj x h) (wn : w ∈ N G z) (xw : G.Adj x w)
    (hw : h ≠ w) :
    x ∉ active G U z ∧ ∀ v ∈ N G z, G.Adj x v → v ≠ h → v = w := by
  have xn : x ∉ N G z := fun xn => (T.out h hh).2 x ((memN G).mp xn) xh.symm
  have eq : (N G z).filter (G.Adj x) = {h,w} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨(mem_inter.mp hh).1,xh⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨wn,xw⟩))) ?_
    simpa [hw,c] using T.cap x (mem_sdiff.mpr ⟨xu,xn⟩)
  constructor
  · intro xa
    obtain ⟨_,u,_,_,e⟩ := active_in G xa
    have n := congrArg Finset.card (eq.symm.trans e)
    simp [hw] at n
  intro v vn xv vh
  have f := mem_filter.mpr ⟨vn,xv⟩
  rw [eq,mem_insert,mem_singleton] at f
  exact f.resolve_left vh

private lemma separated (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (xu : x ∈ U) (xh : G.Adj x h) : ¬ G.Adj x k := by
  intro xk
  obtain ⟨xa,reach⟩ := T.reach hh xu xh (mem_inter.mp kk).1 xk hk
  apply T.nonfree hh kk hk xu xh xa
  intro v vn xv vh b
  exact T.label k kk x xu ((reach v vn xv vh) ▸ bare_reverse G b)

/-- If a label had only four occupied exterior columns, remove
the label and those columns, then insert all eight core neighbours.
Both parts are safe and no edge runs between them. -/
lemma five_columns (hh : h ∈ N G z ∩ U) :
    5 ≤ (occupied G U z h).card := by
  let L := N G h ∩ U
  let C := occupied G U z h
  let R := N G z \ insert h C
  have apart (x : Fin n) (xl : x ∈ L) (v : Fin n) (vr : v ∈ R) : ¬ G.Adj x v := by
    intro xv
    obtain ⟨vn,notin⟩ := mem_sdiff.mp vr
    have hv : h ≠ v := fun eq => notin (mem_insert.mpr (.inl eq.symm))
    by_cases vu : v ∈ U
    · exact T.separated hh (mem_inter.mpr ⟨vn,vu⟩) hv (mem_inter.mp xl).2
        ((memN G).mp (mem_inter.mp xl).1).symm xv
    exact notin (mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨vn,vu⟩,x,xl,xv⟩))
  have dis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro x xl xr
    exact (T.out h hh).2 x ((memN G).mp (mem_sdiff.mp xr).1) ((memN G).mp (mem_inter.mp xl).1)
  have Cn : C ⊆ N G z := (filter_subset _ _).trans sdiff_subset
  have L8 : 8 ≤ L.card := inner_eight G T.D.core (mem_inter.mp hh).2
  have Rn : R.card = 10 - (insert h C).card := by
    rw [show R = N G z \ insert h C from rfl,
      card_sdiff_of_subset (insert_subset (mem_inter.mp hh).1 Cn),T.hd]
  by_contra! few
  have big : 13 ≤ (L ∪ R).card := by
    have lim := card_insert_le h C
    change C.card < 5 at few
    rw [card_union_of_disjoint dis]
    omega
  obtain ⟨q,mq,inc⟩ := large_set G (d := 12) T.D.fail _ big
  obtain ⟨x,xq,zx⟩ := escapes_neighbor G z q mq
  obtain ⟨y,yq,hy⟩ := escapes_neighbor G h q mq
  have xl := (mem_union.mp (inc xq)).resolve_right
    (fun xr => zx ((memN G).mp (mem_sdiff.mp xr).1))
  have yr := (mem_union.mp (inc yq)).resolve_left
    (fun yl => hy ((memN G).mp (mem_inter.mp yl).1))
  exact apart x xl y yr (mq.1.1 xq yq (fun eq => Finset.disjoint_left.mp dis xl (eq.symm ▸ yr)))

private lemma witness (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (wo : w ∈ occupied G U z h) :
    ∃ x ∈ U, x ∉ N G z ∧ x ∉ active G U z ∧ G.Adj x h ∧ Bare G x w ∧
      (∀ v ∈ (N G z).erase w, G.Adj x v → v = h ∧ ¬ Bare G x v) := by
  obtain ⟨wn,x,hx,xw⟩ := mem_filter.mp wo
  obtain ⟨xnh,xu⟩ := mem_inter.mp hx
  have xh := ((memN G).mp xnh).symm
  have hw : h ≠ w := fun e => (mem_sdiff.mp wn).2 (e ▸ (mem_inter.mp hh).2)
  obtain ⟨xa,reach⟩ := T.reach hh xu xh (mem_sdiff.mp wn).1 xw hw
  have bare : Bare G x w := by
    by_contra non
    apply T.nonfree hh kk hk xu xh xa
    intro v vn xv vh
    exact fun b => non ((reach v vn xv vh) ▸ b)
  refine ⟨x,xu,fun e => (T.out h hh).2 x ((memN G).mp e) xh.symm,xa,xh,bare,?_⟩
  intro v vr xv
  have vh : v = h := by
    by_contra diff
    exact (mem_erase.mp vr).1 (reach v (mem_of_mem_erase vr) xv diff)
  exact ⟨vh,fun b => T.label h hh x xu (vh ▸ bare_reverse G b)⟩

private lemma anchor (ah : a ∈ slot G (active G U z) z h) :
    ∀ v ∈ (N G z).erase w, G.Adj a v → v = h ∧ ¬ Bare G a v := by
  intro v vr av
  have eq := slot_own G ah (mem_of_mem_erase vr) av
  have am := (mem_sdiff.mp (mem_filter.mp ah).1).1
  have hu := links_core G U a (by
    obtain ⟨_,u,_,ul,lab⟩ := active_in G am
    have eu := (mem_filter.mp ah).2.symm.trans lab
    have eh : h = u := singleton_inj.mp eu
    exact eh.symm ▸ ul)
  exact ⟨eq,fun b => T.clear a am h hu (eq ▸ b)⟩

/-- A shared exterior column produces two nonadjacent rows x,y.
Together with one carefully chosen single per label, they can replace
that column without creating a maximal clique. -/
lemma no_shared (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (hw : w ∈ occupied G U z h) (kw : w ∈ occupied G U z k) : False := by
  obtain ⟨x,xu,xn,xa,xh,xw,xv⟩ := T.witness hh kk hk hw
  obtain ⟨y,yu,yn,ya,yk,yw,yv⟩ := T.witness kk hh hk.symm kw
  have xy : x ≠ y := fun e => T.separated hh kk hk xu xh (e.symm ▸ yk)
  have noxy : ¬ G.Adj x y := fun e => xw.2 y e yw.1.symm
  obtain ⟨a,ah,na⟩ := T.avoid hh kk hk xh
  obtain ⟨b,bk,nb⟩ := T.avoid kk hh hk.symm yk
  have am := (mem_sdiff.mp (mem_filter.mp ah).1).1
  have bm := (mem_sdiff.mp (mem_filter.mp bk).1).1
  have an := (mem_sdiff.mp (mem_filter.mp ah).1).2
  have bn := (mem_sdiff.mp (mem_filter.mp bk).1).2
  have ax : a ≠ x := fun e => xa (e ▸ am)
  have bx : b ≠ x := fun e => xa (e ▸ bm)
  have ay : a ≠ y := fun e => ya (e ▸ am)
  have by' : b ≠ y := fun e => ya (e ▸ bm)
  have ab : a ≠ b := by rintro rfl; exact hk (slot_unique G ah bk)
  let R := (N G z).erase w
  have rs : R ⊆ N G z := erase_subset _ _
  have wn := (mem_sdiff.mp (mem_filter.mp hw).1).1
  have big : 13 ≤ (insert a (insert b (insert x (insert y R)))).card := by
    have a' : a ∉ insert b (insert x (insert y R)) := by
      simp [ab,ax,ay,show a ∉ R from fun h => an (rs h)]
    have b' : b ∉ insert x (insert y R) := by
      simp [bx,by',show b ∉ R from fun h => bn (rs h)]
    have x' : x ∉ insert y R := by simp [xy,show x ∉ R from fun h => xn (rs h)]
    rw [card_insert_of_notMem a',card_insert_of_notMem b',card_insert_of_notMem x',
      card_insert_of_notMem (show y ∉ R from fun h => yn (rs h))]
    simp [R,card_erase_of_mem wn,T.hd]
  obtain ⟨q,mq,inc⟩ := large_set G (d := 12) T.D.fail _ big
  by_cases xq : x ∈ q
  · have aq : a ∉ q := fun e => na (mq.1.1 xq e ax.symm)
    have yq : y ∉ q := fun e => noxy (mq.1.1 xq e xy)
    apply pair_safe_on G rs hk.symm bx (T.clear b bm x xu) (T.anchor bk) xv q mq
    intro v vq
    have va : v ≠ a := fun e => aq (e ▸ vq)
    have vy : v ≠ y := fun e => yq (e ▸ vq)
    have i := inc vq
    simp only [mem_insert,va,vy,false_or] at i ⊢
    exact i
  by_cases yq : y ∈ q
  · have bq : b ∉ q := fun e => nb (mq.1.1 yq e by'.symm)
    apply pair_safe_on G rs hk ay (T.clear a am y yu) (T.anchor ah) yv q mq
    intro v vq
    have vb : v ≠ b := fun e => bq (e ▸ vq)
    have vx : v ≠ x := fun e => xq (e ▸ vq)
    have i := inc vq
    simp only [mem_insert,vb,vx,false_or] at i ⊢
    exact i
  apply pair_safe_on G rs hk ab (T.clear a am b (active_sub G bm)) (T.anchor ah) (T.anchor bk) q mq
  intro v vq
  have vx : v ≠ x := fun e => xq (e ▸ vq)
  have vy : v ≠ y := fun e => yq (e ▸ vq)
  have i := inc vq
  simp only [mem_insert,vx,vy,false_or] at i ⊢
  exact i

theorem impossible : False := by
  obtain ⟨h,k,hk,eq⟩ := card_eq_two.mp T.two
  have hh : h ∈ N G z ∩ U := by rw [eq]; simp
  have kk : k ∈ N G z ∩ U := by rw [eq]; simp
  have first := T.five_columns hh
  have second := T.five_columns kk
  have dis : Disjoint (occupied G U z h) (occupied G U z k) :=
    Finset.disjoint_left.mpr (fun _ hw kw => T.no_shared hh kk hk hw kw)
  have sub : occupied G U z h ∪ occupied G U z k ⊆ N G z \ U :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have le := card_le_card sub
  rw [card_union_of_disjoint dis] at le
  have eq' := card_sdiff_add_card_inter (N G z) U
  rw [T.hd,T.two] at eq'
  omega

end Setup
end E151Next.Outside.Labels.Ten
#print axioms E151Next.Outside.Labels.Ten.Setup.impossible
