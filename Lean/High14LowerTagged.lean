import High14LowerTwo

namespace E151Next.Frontier14.Slope.Clean
open E151Next.NearFlow (bareCore cross spill rough)
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.Outside.JointColumns (block_safe)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z h k a b w v x y : Fin n}


/-- In two fully labelled repeated columns, a maximal clique in the
two-column exchange must be a bare edge between the columns. -/
lemma collide {G : SimpleGraph (Fin n)} (T : Setup G U z h k a b)
    (hw : w ∈ N G z \ U) (hv : v ∈ N G z \ U)
    (sw : (pile G U a b h k w).card = 2) (sv : (pile G U a b h k v).card = 2)
    (ne : w ≠ v)
    (one : ∀ x ∈ pile G U a b h k w ∪ pile G U a b h k v,
      ∃ t, tag G a b h k x t ∧
        ∀ i ∈ ((N G z).erase w).erase v, G.Adj x i → i = t) :
    ∃ x ∈ pile G U a b h k w, ∃ y ∈ pile G U a b h k v, Bare G x y := by
  by_contra! avoid
  let P := pile G U a b h k w ∪ pile G U a b h k v
  let R := ((N G z).erase w).erase v
  have rs : R ⊆ N G z := (erase_subset _ _).trans (erase_subset _ _)
  have dis : Disjoint (pile G U a b h k w) (pile G U a b h k v) := by
    apply Finset.disjoint_left.mpr
    intro u uw uv
    exact (mem_sdiff.mp hv).2 ((T.combined hw uw).2.2 v
      (mem_erase.mpr ⟨Ne.symm ne,(mem_sdiff.mp hv).1⟩) (T.combined hv uv).2.1.1)
  have info (u : Fin n) (up : u ∈ P) : u ∈ U \ N G z :=
    (mem_union.mp up).elim (fun e => (T.combined hw e).1) (fun e => (T.combined hv e).1)
  have apart : Disjoint P R :=
    Finset.disjoint_left.mpr fun u up ur => (mem_sdiff.mp (info u up)).2 (rs ur)
  have big : 14 ≤ (P ∪ R).card := by
    rw [card_union_of_disjoint apart]
    unfold P R
    rw [card_union_of_disjoint dis,sw,sv,card_erase_of_mem
      (mem_erase.mpr ⟨Ne.symm ne,(mem_sdiff.mp hv).1⟩),card_erase_of_mem (mem_sdiff.mp hw).1,T.hd]
  obtain ⟨q,hq,inc⟩ := large_set G (d := 13) T.bad _ big
  obtain ⟨i,iq,ni⟩ := escapes_neighbor G z q hq
  have ip := (mem_union.mp (inc iq)).resolve_right fun ir => ni ((memN G).mp (rs ir))
  obtain ⟨l,il,io⟩ := one i ip
  have iu := (mem_sdiff.mp (info i ip)).1
  have lm : l ∈ N G z ∩ U := by
    rw [T.pair,mem_insert,mem_singleton]
    exact il.1
  obtain ⟨j,je⟩ := card_pos.mp (show 0 < (q.erase i).card by
    rw [card_erase_of_mem iq];have := hq.2;omega)
  obtain ⟨ji,jq⟩ := mem_erase.mp je
  have safe : ¬ Bare G i j := by
    intro br
    rcases mem_union.mp (inc jq) with jp|jr
    · rcases mem_union.mp ip with iw|iv <;> rcases mem_union.mp jp with jw|jv
      · exact br.2 w (T.combined hw iw).2.1.1 (T.combined hw jw).2.1.1
      · exact avoid i iw j jv br
      · exact avoid j jw i iv (bare_reverse G br)
      exact br.2 v (T.combined hv iv).2.1.1 (T.combined hv jv).2.1.1
    exact T.low _ iu _ ((io _ jr br.1).symm ▸ lm) br
  obtain ⟨p,pq,pi,pj⟩ := extra_vertex G hq iq jq ji.symm safe
  have ij := hq.1.1 iq jq ji.symm
  have ip' := hq.1.1 iq pq pi.symm
  have jp' := hq.1.1 jq pq pj.symm
  have miss {c d : Fin n} (cp : c ∈ P) (dr : d ∈ R) (ic : G.Adj i c)
      (id' : G.Adj i d) (cd : G.Adj c d) : False := by
    obtain ⟨r,rc,co⟩ := one c cp
    exact tags_differ G il rc ic ((io d dr id').symm.trans (co d dr cd))
  rcases mem_union.mp (inc jq) with jP|jR <;> rcases mem_union.mp (inc pq) with pP|pR
  · obtain ⟨r,jr,_⟩ := one j jP
    obtain ⟨s,ps,_⟩ := one p pP
    have lr := tags_differ G il jr ij
    have ls := tags_differ G il ps ip'
    have rr := tags_differ G jr ps jp'
    have li := il.1
    have ri := jr.1
    have si := ps.1
    omega
  · exact miss jP pR ij ip' jp'
  · exact miss pP jR ip' ij jp'.symm
  exact pj ((io _ pR ip').trans (io _ jR ij).symm)


end E151Next.Frontier14.Slope.Clean
#print axioms E151Next.Frontier14.Slope.Clean.collide
