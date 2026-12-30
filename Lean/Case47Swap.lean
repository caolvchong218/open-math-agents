import Degree11

namespace E151Next

open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- A counterexample must have a large maximal clique inside every
eleven-element set, since otherwise its complement is a transversal. -/
private lemma swap_clique (bad : ¬ G.cliqueTransversalNumber ≤ n - 11)
    (S : Finset (Fin n)) (sz : 11 ≤ S.card) :
    ∃ q, G.IsBigMaximalClique q ∧ q ⊆ S := by
  by_contra miss
  have hit : G.IsCliqueTransversal Sᶜ := by
    intro q hq
    by_contra! skip
    apply miss
    refine ⟨q,hq,?_⟩
    intro v hv
    exact not_not.mp (fun h => skip v hv (mem_compl.mpr h))
  apply bad
  refine (csInf_le' (show Sᶜ.card ∈ {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}
    from ⟨Sᶜ, hit, rfl⟩)).trans ?_
  rw [card_compl,Fintype.card_fin]
  exact Nat.sub_le_sub_left sz n

/-- A pivot for y is any neighbour x of u in a maximal clique
contained in the neighbourhood of u enlarged by y. -/
private def Pivot (u y x : Fin n) : Prop :=
  x ∈ N G u ∧ G.Adj y x ∧
    ∃ q, G.IsBigMaximalClique q ∧ q ⊆ insert y (N G u) ∧ y ∈ q ∧ x ∈ q

private lemma exists_pivot (bad : ¬ G.cliqueTransversalNumber ≤ n - 11)
    (u : Fin n) (hd : (N G u).card = 10) (y : Fin n) (hy : y ∈ outer G u) :
    ∃ x, Pivot G u y x := by
  have yn : y ∉ N G u := fun h => (mem_filter.mp hy).2.2 ((memN G).mp h)
  obtain ⟨q,hq,hsub⟩ := swap_clique G bad (insert y (N G u)) (by simp [yn,hd])
  have yq : y ∈ q := by
    obtain ⟨z,hz,hn⟩ := escapes_neighbor G u q hq
    rcases mem_insert.mp (hsub hz) with rfl|h
    · exact hz
    exact (hn ((memN G).mp h)).elim
  have ne : (q.erase y).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem yq]
    have := hq.2
    omega
  obtain ⟨x,hx⟩ := ne
  obtain ⟨nxy,xq⟩ := mem_erase.mp hx
  exact ⟨x,(mem_insert.mp (hsub xq)).resolve_left nxy,
    hq.1.1 yq xq (Ne.symm nxy),q,hq,hsub,yq,xq⟩

private lemma swap_bare {p : Finset (Fin n)} (hp : G.IsBigMaximalClique p)
    {y x : Fin n} (two : ∀ a ∈ p, a = y ∨ a = x) :
    ∀ v, G.Adj y v → ¬ G.Adj x v := by
  intro v yv xv
  obtain ⟨a,ha,na⟩ := escapes_neighbor G v p hp
  rcases two a ha with rfl|rfl
  · exact na yv.symm
  · exact na xv.symm

/-- If two outside vertices have the same pivot, consider a maximal clique
in the set with that pivot replaced by both vertices. Any new vertex y of
this clique with at most two witnesses has exactly two. Both incident
edges to those witnesses are in no triangle. -/
private lemma swap_forces_dual {u x y z : Fin n}
    (py : Pivot G u y x) (pz : Pivot G u z x) (cy : c G u y ≤ 2)
    {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q)
    (hqsub : ∀ a ∈ q, a = y ∨ a = z ∨ a ∈ (N G u).erase x) (yq : y ∈ q) :
    c G u y = 2 ∧ ∀ w ∈ N G u, G.Adj y w → ∀ v, G.Adj y v → ¬ G.Adj w v := by
  obtain ⟨xn,yx,p,hp,hps,yp,xp⟩ := py
  obtain ⟨w,wq,nxw⟩ := escapes_neighbor G x q hq
  have wy : w ≠ y := by rintro rfl; exact nxw yx.symm
  have wz : w ≠ z := by rintro rfl; exact nxw pz.2.1.symm
  obtain ⟨wx,wn⟩ := mem_erase.mp (((hqsub w wq).resolve_left wy).resolve_left wz)
  have yw := hq.1.1 yq wq (Ne.symm wy)
  have pair : ({x,w} : Finset (Fin n)) = (N G u).filter (G.Adj y) := by
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨xn,yx⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨wn,yw⟩))) ?_
    simpa [Ne.symm wx] using (show ((N G u).filter (G.Adj y)).card ≤ 2 from cy)
  have classify (a : Fin n) (an : a ∈ N G u) (ya : G.Adj y a) : a = x ∨ a = w := by
    have : a ∈ ({x,w} : Finset (Fin n)) := pair.symm ▸ mem_filter.mpr ⟨an,ya⟩
    simpa using this
  have barex : ∀ v, G.Adj y v → ¬ G.Adj x v := by
    apply swap_bare G hp
    intro a ha
    rcases mem_insert.mp (hps ha) with h|h
    · exact .inl h
    by_cases ay : a = y
    · exact .inl ay
    right
    rcases classify a h (hp.1.1 yp ha (Ne.symm ay)) with hax|rfl
    · exact hax
    exact (nxw (hp.1.1 xp ha (Ne.symm wx))).elim
  have barew : ∀ v, G.Adj y v → ¬ G.Adj w v := by
    apply swap_bare G hq
    intro a ha
    by_cases ay : a = y
    · exact .inl ay
    have ya := hq.1.1 yq ha (Ne.symm ay)
    rcases (hqsub a ha).resolve_left ay with rfl|an
    · exact (barex a ya pz.2.1.symm).elim
    exact .inr ((classify a (mem_of_mem_erase an) ya).resolve_left (mem_erase.mp an).1)
  constructor
  · unfold c
    rw [← pair]
    simp [Ne.symm wx]
  · intro a an ya
    rcases classify a an ya with rfl|rfl
    · exact barex
    · exact barew

/-- At a full-degree vertex, the outside vertices reached at most twice
inject into its neighbourhood, except for vertices reached twice through
two edges lying in no triangle. -/
theorem ordinary_bound (_H : DegreeData G) (bad : ¬ G.cliqueTransversalNumber ≤ n - 11)
    (u : Fin n) (hd : (N G u).card = 10) :
    ((outer G u).filter (fun y => c G u y ≤ 2 ∧ ¬ (c G u y = 2 ∧
      ∀ w ∈ N G u, G.Adj y w → ∀ z, G.Adj y z → ¬ G.Adj w z))).card ≤ 10 := by
  have exist (y : Fin n) : ∃ x, y ∈ outer G u → Pivot G u y x := by
    by_cases h : y ∈ outer G u
    · obtain ⟨x,hx⟩ := exists_pivot G bad u hd y h
      exact ⟨x,fun _ => hx⟩
    exact ⟨u,fun hy => (h hy).elim⟩
  choose f hf using exist
  refine le_trans ?_ hd.le
  refine card_le_card_of_injOn f (fun y hy => (hf y (mem_filter.mp hy).1).1) ?_
  intro y hy z hz same
  by_contra ne
  obtain ⟨yo,cy,ny⟩ := mem_filter.mp hy
  obtain ⟨zo,cz,nz⟩ := mem_filter.mp hz
  let x := f y
  have py : Pivot G u y x := hf y yo
  have pz : Pivot G u z x := by unfold x; rw [same]; exact hf z zo
  have yn : y ∉ N G u := fun h => (mem_filter.mp yo).2.2 ((memN G).mp h)
  have zn : z ∉ N G u := fun h => (mem_filter.mp zo).2.2 ((memN G).mp h)
  have sz : 11 ≤ (insert y (insert z ((N G u).erase x))).card := by
    have ye : y ∉ insert z ((N G u).erase x) := by simp [ne,yn]
    have ze : z ∉ (N G u).erase x := by simp [zn]
    rw [card_insert_of_notMem ye,card_insert_of_notMem ze,card_erase_of_mem py.1,hd]
  obtain ⟨q,hq,sub⟩ := swap_clique G bad _ sz
  have split (a : Fin n) (ha : a ∈ q) : a = y ∨ a = z ∨ a ∈ (N G u).erase x := by
    simpa only [mem_insert] using sub ha
  obtain ⟨a,ha,na⟩ := escapes_neighbor G u q hq
  rcases split a ha with rfl|rfl|h
  · exact ny (swap_forces_dual G py pz cy hq split ha)
  · exact nz (swap_forces_dual G pz py cz hq
      (fun b hb => by
        rcases split b hb with h|h|h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)) ha)
  exact na ((memN G).mp (mem_of_mem_erase h))

end E151Next

#print axioms E151Next.ordinary_bound
