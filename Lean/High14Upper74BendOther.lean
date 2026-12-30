import High14Upper74BendMany
namespace E151Next.Frontier14.Slope.Bend
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.NearFlow (bareCore spill cross rough)
open E151Next.NearFlow.Press22 (spokes spokes_ind spokes_link)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b w v x y : Fin n}
open Doubled (doubles)




lemma no_other (D : Data G U) (hd : (N G z).card = 12)
    (slotA : a ∈ slot G W z h) (af : a ∈ freeSet G z)
    (bh : Bare G b h) (ab : a ≠ b) (bn : b ∉ N G z)
    (both : (N G z).filter (G.Adj b) = {h,k}) (good : ¬ Bare G b k)
    (zh : Bare G z h) (clean : ∀ y ∈ W, ¬ Bare G a y)
    (bw : b ∉ W) (yw : y ∈ W) (yf : y ∈ freeSet G z) : y = a := by
  by_contra ya0
  have ya : y ≠ a := ya0
  have hw := (memN G).mpr zh.1
  have ah := slot_adj G slotA
  have an := (mem_sdiff.mp (mem_filter.mp slotA).1).2
  have yh : G.Adj y h := by
    obtain ⟨q,hq,sub,aq,yq⟩ := free_clique G (d := 12) D.fail hd af yf ya.symm
    obtain ⟨i,iq,ia,iy⟩ := extra_vertex G hq aq yq ya.symm (clean y yw)
    have inz := (mem_insert.mp ((mem_insert.mp (sub iq)).resolve_left ia)).resolve_left iy
    have ih := slot_own G slotA inz (hq.1.1 aq iq ia.symm)
    exact ih ▸ hq.1.1 yq iq iy.symm
  have byn : ¬ G.Adj b y := fun by' => bh.2 y by' yh.symm
  have ban : ¬ G.Adj b a := fun ba => bh.2 a ba ah.symm
  have yb : y ≠ b := fun ey => bw (ey ▸ yw)
  have yn : y ∉ N G z := by
    intro m
    exact zh.2 y ((memN G).mp m) yh.symm
  let R := (N G z).erase h
  have as0 : a ∉ R := fun m => an (mem_of_mem_erase m)
  have bs : b ∉ R := fun m => bn (mem_of_mem_erase m)
  have ys : y ∉ R := fun m => yn (mem_of_mem_erase m)
  have huge : 14 ≤ (insert b (insert a (insert y R))).card := by
    rw [card_insert_of_notMem (by simp [ab.symm,yb.symm,bs]),card_insert_of_notMem (by simp [ya.symm,as0]),
      card_insert_of_notMem ys]
    unfold R
    rw [card_erase_of_mem hw,hd]
  obtain ⟨q,hq,sub⟩ := large_set G (d := 13) D.fail _ huge
  by_cases bq : b ∈ q
  · have eq {i : Fin n} (iq : i ∈ q) (ib : i ≠ b) : i = k := by
      have bi := hq.1.1 bq iq ib.symm
      rcases mem_insert.mp ((mem_insert.mp (sub iq)).resolve_left ib) with e|m
      · exact (ban (e ▸ bi)).elim
      rcases mem_insert.mp m with e|r
      · exact (byn (e ▸ bi)).elim
      have col := mem_filter.mpr ⟨mem_of_mem_erase r,bi⟩
      rw [both,mem_insert,mem_singleton] at col
      exact col.resolve_left (mem_erase.mp r).1
    obtain ⟨i,im⟩ := card_pos.mp (show 0 < (q.erase b).card by rw [card_erase_of_mem bq];have := hq.2;omega)
    obtain ⟨ib,iq⟩ := mem_erase.mp im
    have ik := eq iq ib
    subst i
    obtain ⟨j,jq,jb,jk⟩ := extra_vertex G hq bq iq ib.symm good
    exact jk (eq jq jb)
  by_cases aq : a ∈ q
  · obtain ⟨i,iq,m⟩ := escapes_neighbor G h q hq
    rcases mem_insert.mp ((mem_insert.mp (sub iq)).resolve_left
      (fun e => bq (e ▸ iq))) with ia|r
    · exact m (ia.symm ▸ ah.symm)
    rcases mem_insert.mp r with iy|ir
    · exact m (iy.symm ▸ yh.symm)
    have ai : a ≠ i := fun e => an (e.symm ▸ mem_of_mem_erase ir)
    exact (mem_erase.mp ir).1 (slot_own G slotA (mem_of_mem_erase ir) (hq.1.1 aq iq ai))
  apply (mem_filter.mp yf).2
  refine ⟨q,hq,?_⟩
  intro i iq
  have m := (mem_insert.mp ((mem_insert.mp (sub iq)).resolve_left
    (fun e => bq (e ▸ iq)))).resolve_left (fun e => aq (e ▸ iq))
  exact (mem_insert.mp m).elim (fun e => mem_insert.mpr (.inl e)) (fun r => mem_insert_of_mem (mem_of_mem_erase r))

end E151Next.Frontier14.Slope.Bend
#print axioms E151Next.Frontier14.Slope.Bend.no_other
