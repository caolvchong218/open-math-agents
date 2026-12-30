import High13Four61
import High13OutsideCommon
import High13Swap21Defs
import High13Two23

namespace E151Next.Outside.Labels.Ten

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U V : Finset (Fin n)} {z : Fin n}

/- This is the local two-exchange argument with its equality information
retained. The auxiliary triangle lemmas follow High13SwapSinglesLocal. -/
private structure Tri (a b c : Fin n) : Prop where
  ab : G.Adj a b
  ac : G.Adj a c
  bc : G.Adj b c
  no : ∀ w, G.Adj w a → G.Adj w b → ¬ G.Adj w c

private lemma tri_of {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q)
    {a b c : Fin n} (aq : a ∈ q) (bq : b ∈ q) (cq : c ∈ q)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (sub : ∀ w ∈ q, w = a ∨ w = b ∨ w = c) : Tri G a b c := by
  refine ⟨hq.1.1 aq bq ab,hq.1.1 aq cq ac,hq.1.1 bq cq bc,?_⟩
  intro w wa wb wc
  obtain ⟨p,pq,miss⟩ := escapes_neighbor G w q hq
  rcases sub p pq with rfl|rfl|rfl
  · exact miss wa
  · exact miss wb
  exact miss wc

private lemma pair_safe (D : SinglesData G U V z) {x y h k : Fin n}
    (hh : h ∈ N G z ∩ U) (hk : k ∈ N G z ∩ U)
    (hx : x ∈ slot G V z h) (hy : y ∈ slot G V z k) (ne : h ≠ k) :
    Safe G (insert x (insert y (N G z))) := by
  intro q hq inc
  have xq : x ∈ q := by
    by_contra m
    apply (mem_filter.mp (slot_free_local G D.zo D.sub D.label hk hy)).2
    exact ⟨q,hq,fun _ ha => (mem_insert.mp (inc ha)).resolve_left (fun e => m (e ▸ ha))⟩
  have yq : y ∈ q := by
    by_contra m
    apply (mem_filter.mp (slot_free_local G D.zo D.sub D.label hh hx)).2
    refine ⟨q,hq,?_⟩
    intro a ha
    rcases mem_insert.mp (inc ha) with e|h
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => m (e ▸ ha)))
  have xy : x ≠ y := by rintro rfl; exact ne (slot_unique G hx hy)
  obtain ⟨a,aq,ax,ay⟩ := extra_vertex G hq xq yq xy
    (D.no x (mem_sdiff.mp (mem_filter.mp hx).1).1 y (mem_sdiff.mp (mem_filter.mp hy).1).1)
  have az := (mem_insert.mp ((mem_insert.mp (inc aq)).resolve_left ax)).resolve_left ay
  exact ne ((slot_own G hx az (hq.1.1 xq aq ax.symm)).symm.trans
    (slot_own G hy az (hq.1.1 yq aq ay.symm)))

private lemma triple (D : SinglesData G U V z) {x y r h k l : Fin n}
    (hh : h ∈ N G z ∩ U) (hk : k ∈ N G z ∩ U) (hl : l ∈ N G z ∩ U)
    (hx : x ∈ slot G V z h) (hy : y ∈ slot G V z k) (hr : r ∈ slot G V z l)
    (xy : x ≠ y) (hl' : h ≠ l) (kl' : k ≠ l) :
    Tri G x y r ∨ (h = k ∧ Tri G x y h) := by
  have xn := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have yn := (mem_sdiff.mp (mem_filter.mp hy).1).2
  have rn := (mem_sdiff.mp (mem_filter.mp hr).1).2
  have xr : x ≠ r := by rintro rfl; exact hl' (slot_unique G hx hr)
  have yr : y ≠ r := by rintro rfl; exact kl' (slot_unique G hy hr)
  have big : 13 ≤ (insert x (insert y (insert r (N G z)))).card := by
    have mx : x ∉ insert y (insert r (N G z)) := by simp [xy,xr,xn]
    have my : y ∉ insert r (N G z) := by simp [yr,yn]
    rw [card_insert_of_notMem mx,card_insert_of_notMem my,card_insert_of_notMem rn,D.hd]
  obtain ⟨q,hq,inc⟩ := large_set G (d := 12) D.bad _ big
  have xq : x ∈ q := by
    by_contra m
    exact pair_safe G D hk hl hy hr kl' q hq
      (fun _ ha => (mem_insert.mp (inc ha)).resolve_left (fun e => m (e ▸ ha)))
  have yq : y ∈ q := by
    by_contra m
    apply pair_safe G D hh hl hx hr hl' q hq
    intro a ha
    rcases mem_insert.mp (inc ha) with e|a'
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem ((mem_insert.mp a').resolve_left (fun e => m (e ▸ ha)))
  have rem (a : Fin n) (aq : a ∈ q) (ax : a ≠ x) (ay : a ≠ y) :
      a = r ∨ a ∈ N G z :=
    mem_insert.mp ((mem_insert.mp ((mem_insert.mp (inc aq)).resolve_left ax)).resolve_left ay)
  by_cases rq : r ∈ q
  · left
    apply tri_of G hq xq yq rq xy xr yr
    intro a aq
    by_cases ax : a = x
    · exact .inl ax
    by_cases ay : a = y
    · exact .inr (.inl ay)
    refine .inr (.inr ?_)
    by_contra ar
    have an := (rem a aq ax ay).resolve_left ar
    exact hl' ((slot_own G hx an (hq.1.1 xq aq (Ne.symm ax))).symm.trans
      (slot_own G hr an (hq.1.1 rq aq (Ne.symm ar))))
  obtain ⟨a,aq,ax,ay⟩ := extra_vertex G hq xq yq xy
    (D.no x (mem_sdiff.mp (mem_filter.mp hx).1).1 y (mem_sdiff.mp (mem_filter.mp hy).1).1)
  have an := (rem a aq ax ay).resolve_left (fun e => rq (e ▸ aq))
  have ah := slot_own G hx an (hq.1.1 xq aq ax.symm)
  have ak := slot_own G hy an (hq.1.1 yq aq ay.symm)
  right
  refine ⟨ah.symm.trans ak,tri_of G hq xq yq (ah ▸ aq) xy (slot_adj G hx).ne
    (fun e => ay (ah.trans e.symm)) ?_⟩
  intro b bq
  by_cases bx : b = x
  · exact .inl bx
  by_cases by' : b = y
  · exact .inr (.inl by')
  have bn := (rem b bq bx by').resolve_left (fun e => rq (e ▸ bq))
  exact .inr (.inr (slot_own G hx bn (hq.1.1 xq bq (Ne.symm bx))))

/-- In the saturated two-plus-two case, the two rows with a given
label form a maximal triangle with that label. In particular, a
common neighbour of both labels misses at least one row in each pair. -/
private lemma missing (D : SinglesData G U V z)
    {h k y : Fin n} (ht : h ∈ N G z ∩ U) (kt : k ∈ N G z ∩ U)
    (hk : h ≠ k) (hs : (slot G V z h).card = 2) (ks : (slot G V z k).card = 2)
    (yh : G.Adj y h) : ∃ a ∈ slot G V z h, ¬ G.Adj y a := by
  by_contra! full
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp hs
  obtain ⟨i,j,ij,eq'⟩ := card_eq_two.mp ks
  have ah : a ∈ slot G V z h := by rw [eq]; simp
  have bh : b ∈ slot G V z h := by rw [eq]; simp
  have ik : i ∈ slot G V z k := by rw [eq']; simp
  have jk : j ∈ slot G V z k := by rw [eq']; simp
  have ni : ¬ Tri G a b h := fun tr => tr.no y (full a ah) (full b bh) yh
  have t1 := (triple G D ht ht kt ah bh ik ab hk hk).resolve_right (fun p => ni p.2)
  have t2 := (triple G D ht ht kt ah bh jk ab hk hk).resolve_right (fun p => ni p.2)
  have edge := (triple G D kt kt ht ik jk ah ij hk.symm hk.symm).elim
    (fun t => t.ab) (fun t => t.2.ab)
  exact t1.no j t2.ac.symm t2.bc.symm edge.symm



open E151Next.NearFlow E151Next.Outside.Counting E151Next.Outside.Joint
variable {a b h k w x y : Fin n}

/-- All four available rows and both core labels are free of internal
bare edges. The centre z is exterior, and no third walk is available. -/
structure Setup (U : Finset (Fin n)) (z : Fin n) : Prop where
  D : NearFlow.Data G U
  zo : z ∉ U
  hd : (N G z).card = 10
  out : ∀ v ∈ N G z ∩ U, Bare G z v
  clear : ∀ u ∈ active G U z, ∀ v ∈ U, ¬ Bare G u v
  label : ∀ u ∈ N G z ∩ U, ∀ v ∈ U, ¬ Bare G u v
  cap : ∀ u ∈ U \ N G z, c G z u ≤ 2
  size : (active G U z).card = 4
  two : (N G z ∩ U).card = 2

namespace Setup
variable {G} (T : Setup G U z)
include T

lemma data : SinglesData G U (active G U z) z :=
  ⟨T.D.fail,T.zo,active_sub G,
    fun x hx y hy => T.clear x hx y (active_sub G hy),
    fun _ h => active_clean G h,T.hd⟩

lemma slots (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k) :
    (slot G (active G U z) z h).card = 2 := by
  let V := active G U z
  have big : 4 ≤ (pool G U V z).card :=
    T.size.ge.trans (card_le_card (into_pool G (Subset.refl _)))
  have pair : N G z ∩ U = {h,k} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr kk))
      (by simp [hk,T.two])
  have both := big
  rw [pool_card,pair,sum_pair hk] at both
  have lim := slot_cap G (V := V) T.D.fail (mem_inter.mp kk).1
  rw [T.hd] at lim
  have hp : (slot G V z h).Nonempty := card_pos.mp (by unfold slot at *; omega)
  exact Four.saturated_pair G T.D.fail T.zo T.data.sub T.data.no T.data.label T.hd big h hh hp

lemma avoid (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U)
    (hk : h ≠ k) (xh : G.Adj x h) :
    ∃ a ∈ slot G (active G U z) z h, ¬ G.Adj x a :=
  missing G T.data hh kk hk (T.slots hh kk hk) (T.slots kk hh hk.symm) xh

lemma row_safe (hh : h ∈ N G z ∩ U) (xu : x ∈ U)
    (bk : b ∈ slot G (active G U z) z k)
    (xb : x ≠ b) (miss : ¬ G.Adj x b ∨ ¬ G.Adj x k)
    (clean : ∀ v ∈ N G z, G.Adj x v → v ≠ h → ¬ Bare G x v)
    (q : Finset (Fin n)) (mq : G.IsBigMaximalClique q)
    (xq : x ∈ q) (sub : q ⊆ insert x (insert b (N G z)))
    (xh : G.Adj x h) : False := by
  have rest {v : Fin n} (vq : v ∈ q) (vx : v ≠ x) (vb : v ≠ b) : v ∈ N G z :=
    (mem_insert.mp ((mem_insert.mp (sub vq)).resolve_left vx)).resolve_left vb
  have bq : b ∉ q := by
    intro bq
    obtain ⟨v,vq,vb,vx⟩ := extra_vertex G mq bq xq xb.symm
      (T.clear b (mem_sdiff.mp (mem_filter.mp bk).1).1 x xu)
    have eq := slot_own G bk (rest vq vx vb) (mq.1.1 bq vq vb.symm)
    exact (miss.resolve_left (not_not.mpr (mq.1.1 xq bq xb))) (eq ▸ mq.1.1 xq vq vx.symm)
  have pos : 0 < (q.erase x).card := by
    rw [card_erase_of_mem xq]
    have := mq.2
    omega
  obtain ⟨v,ve⟩ := card_pos.mp pos
  obtain ⟨vx,vq⟩ := mem_erase.mp ve
  have vn := rest vq vx (fun eq => bq (eq ▸ vq))
  have xv := mq.1.1 xq vq vx.symm
  have nb : ¬ Bare G x v := by
    by_cases vh : v = h
    · subst v
      exact fun e => T.label h hh x xu (bare_reverse G e)
    exact clean v vn xv vh
  obtain ⟨u,uq,ux,uv⟩ := extra_vertex G mq xq vq vx.symm nb
  have un := rest uq ux (fun eq => bq (eq ▸ uq))
  have xu' := mq.1.1 xq uq ux.symm
  have yn : x ∉ N G z := fun e => (T.out h hh).2 x ((memN G).mp e) xh.symm
  have inc : (insert h ({u,v} : Finset (Fin n))) ⊆ (N G z).filter (G.Adj x) :=
    insert_subset (mem_filter.mpr ⟨(mem_inter.mp hh).1,xh⟩)
      (insert_subset (mem_filter.mpr ⟨un,xu'⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨vn,xv⟩)))
  have ev := mq.1.1 uq vq uv
  have hu : h ≠ u := by rintro rfl; exact (T.out h hh).2 v ((memN G).mp vn) ev
  have hv : h ≠ v := by rintro rfl; exact (T.out h hh).2 u ((memN G).mp un) ev.symm
  have size := (card_le_card inc).trans (T.cap x (mem_sdiff.mpr ⟨xu,yn⟩))
  simp [hu,hv,uv] at size

lemma nonfree (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (xu : x ∈ U) (xh : G.Adj x h)
    (xa : x ∉ active G U z)
    (clean : ∀ v ∈ N G z, G.Adj x v → v ≠ h → ¬ Bare G x v) : False := by
  obtain ⟨a,ah,na⟩ := T.avoid hh kk hk xh
  obtain ⟨b,bk,miss⟩ : ∃ b ∈ slot G (active G U z) z k,
      ¬ G.Adj x b ∨ ¬ G.Adj x k := by
    by_cases xk : G.Adj x k
    · obtain ⟨b,bk,nb⟩ := T.avoid kk hh hk.symm xk
      exact ⟨b,bk,.inl nb⟩
    obtain ⟨b,bk⟩ := card_pos.mp (by rw [T.slots kk hh hk.symm]; decide :
      0 < (slot G (active G U z) z k).card)
    exact ⟨b,bk,.inr xk⟩
  have ax : a ≠ x := fun e => xa (e ▸ (mem_sdiff.mp (mem_filter.mp ah).1).1)
  have bx : b ≠ x := fun e => xa (e ▸ (mem_sdiff.mp (mem_filter.mp bk).1).1)
  have ab : a ≠ b := by rintro rfl; exact hk (slot_unique G ah bk)
  have an := (mem_sdiff.mp (mem_filter.mp ah).1).2
  have bn := (mem_sdiff.mp (mem_filter.mp bk).1).2
  have xn : x ∉ N G z := fun e => (T.out h hh).2 x ((memN G).mp e) xh.symm
  have big : 13 ≤ (insert a (insert b (insert x (N G z)))).card := by
    simp [ab,ax,bx,an,bn,xn,T.hd]
  obtain ⟨q,mq,sub⟩ := large_set G (d := 12) T.D.fail _ big
  by_cases xq : x ∈ q
  · have aq : a ∉ q := fun e => na (mq.1.1 xq e ax.symm)
    refine T.row_safe hh xu bk bx.symm miss clean q mq xq ?_ xh
    intro v vq
    have i := (mem_insert.mp (sub vq)).resolve_left (fun e => aq (e ▸ vq))
    rw [insert_comm]
    exact i
  apply pair_safe G T.data hh kk ah bk hk q mq
  intro v vq
  have vx : v ≠ x := fun e => xq (e ▸ vq)
  have := sub vq
  simp only [mem_insert,vx,false_or] at this ⊢
  exact this

end Setup
end E151Next.Outside.Labels.Ten
#print axioms E151Next.Outside.Labels.Ten.Setup.nonfree
