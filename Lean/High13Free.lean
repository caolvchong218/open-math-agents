import HighSwapFour
import Mathlib.Combinatorics.SetFamily.LYM

namespace E151Next.HighSwap
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n))

/-- Outside vertices which can be added to the neighbourhood without
creating a maximal clique of size at least two. -/
noncomputable def freeSet (u : Fin n) : Finset (Fin n) :=
  (outer G u).filter fun y => ¬ ∃ q, G.IsBigMaximalClique q ∧ q ⊆ insert y (N G u)

lemma free_clique (bad : ¬ G.cliqueTransversalNumber ≤ n - (d+2))
    {u : Fin n} (hd : (N G u).card = d) {y z : Fin n}
    (hy : y ∈ freeSet G u) (hz : z ∈ freeSet G u) (yz : y ≠ z) :
    ∃ q, G.IsBigMaximalClique q ∧ q ⊆ insert y (insert z (N G u)) ∧ y ∈ q ∧ z ∈ q := by
  have non {v : Fin n} (h : v ∈ freeSet G u) : v ∉ N G u :=
    fun e => (mem_filter.mp (mem_filter.mp h).1).2.2 ((memN G).mp e)
  obtain ⟨q,hq,sub⟩ := large_set G (d := d+1) bad (insert y (insert z (N G u)))
    (by simp [yz,non hy,non hz,hd])
  refine ⟨q,hq,sub,?_,?_⟩
  · by_contra miss
    apply (mem_filter.mp hz).2
    refine ⟨q,hq,fun a ha => ?_⟩
    exact (mem_insert.mp (sub ha)).resolve_left (fun e => miss (e ▸ ha))
  · by_contra miss
    apply (mem_filter.mp hy).2
    refine ⟨q,hq,fun a ha => ?_⟩
    rcases mem_insert.mp (sub ha) with e|h
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => miss (e ▸ ha)))

lemma free_adj (bad : ¬ G.cliqueTransversalNumber ≤ n - (d+2))
    {u : Fin n} (hd : (N G u).card = d) {y z : Fin n}
    (hy : y ∈ freeSet G u) (hz : z ∈ freeSet G u) (yz : y ≠ z) :
    G.Adj y z := by
  obtain ⟨q,hq,_,yq,zq⟩ := free_clique G bad hd hy hz yz
  exact hq.1.1 yq zq yz

/-- Fix y. The traces of all the other free vertices on W(y) are
pairwise incomparable, since a third free vertex cannot extend a maximal clique. -/
theorem free_sperner (bad : ¬ G.cliqueTransversalNumber ≤ n - (d+2))
    {u : Fin n} (hd : (N G u).card = d) {y : Fin n} (hy : y ∈ freeSet G u) :
    (freeSet G u).card ≤ (c G u y).choose (c G u y / 2) + 1 := by
  let J := (freeSet G u).erase y
  let R (z : Fin n) : Finset ↥(W G u y) := univ.filter fun v => G.Adj z v.val
  have ant {z w : Fin n} (hz : z ∈ J) (hw : w ∈ J) (sub : R z ⊆ R w) : z = w := by
    by_contra zw
    obtain ⟨zy,hz'⟩ := mem_erase.mp hz
    obtain ⟨wy,hw'⟩ := mem_erase.mp hw
    obtain ⟨q,hq,qsub,yq,zq⟩ := free_clique G bad hd hy hz' zy.symm
    obtain ⟨v,vq,miss⟩ := escapes_neighbor G w q hq
    apply miss
    rcases mem_insert.mp (qsub vq) with e|h
    · exact e.symm ▸ free_adj G bad hd hw' hy wy
    rcases mem_insert.mp h with e|hv
    · exact e.symm ▸ free_adj G bad hd hw' hz' (Ne.symm zw)
    have vy : v ≠ y := fun e => (mem_filter.mp (mem_filter.mp hy).1).2.2 ((memN G).mp (e ▸ hv))
    have vz : v ≠ z := fun e => (mem_filter.mp (mem_filter.mp hz').1).2.2 ((memN G).mp (e ▸ hv))
    let t : ↥(W G u y) := ⟨v,mem_filter.mpr ⟨hv,hq.1.1 yq vq vy.symm⟩⟩
    have ht : t ∈ R z := mem_filter.mpr ⟨mem_univ _,hq.1.1 zq vq vz.symm⟩
    exact (mem_filter.mp (sub ht)).2
  have ac : IsAntichain (· ⊆ ·) (↑(J.image R) : Set (Finset ↥(W G u y))) := by
    intro a ha b hb ne sub
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    exact ne (congrArg R (ant hz hw sub))
  have bound := ac.sperner
  have inj : Set.InjOn R ↑J := fun _ h _ h' e => ant h h' (le_of_eq e)
  rw [card_image_of_injOn inj,Fintype.card_coe] at bound
  have sz : J.card + 1 = (freeSet G u).card := card_erase_add_one hy
  exact sz ▸ Nat.add_le_add_right bound 1

/-- Four-unit shortfalls of free vertices add up to at most six.
The three nonzero cases use 2·3, 3·2 and 4·1 respectively. -/
theorem free_loss (bad : ¬ G.cliqueTransversalNumber ≤ n - (d+2))
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    {u : Fin n} (hd : (N G u).card = d) :
    (∑ y ∈ freeSet G u, (4 - c G u y)) ≤ 6 := by
  by_cases emp : (freeSet G u).Nonempty
  · have one (y : Fin n) (hy : y ∈ freeSet G u) :
        (freeSet G u).card * (4 - c G u y) ≤ 6 := by
      have b := free_sperner G bad hd hy
      have pos : 0 < c G u y := by
        obtain ⟨_,ne,na⟩ := mem_filter.mp (mem_filter.mp hy).1
        obtain ⟨w,uw,yw⟩ := diam u y (by solve | exact ne | exact Ne.symm ne) na
        exact card_pos.mpr ⟨w,mem_filter.mpr ⟨(memN G).mpr uw,yw⟩⟩
      rcases le_or_gt 4 (c G u y) with h|h
      · simp [Nat.sub_eq_zero_of_le h]
      interval_cases c G u y <;> norm_num [Nat.choose] at b ⊢ <;> omega
    have total := sum_le_sum one
    rw [← mul_sum, sum_const, smul_eq_mul] at total
    exact Nat.le_of_mul_le_mul_left total (card_pos.mpr emp)
  simp [not_nonempty_iff_eq_empty.mp emp]

end E151Next.HighSwap
#print axioms E151Next.HighSwap.free_sperner
#print axioms E151Next.HighSwap.free_loss
