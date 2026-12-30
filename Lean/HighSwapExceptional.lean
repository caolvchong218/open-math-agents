import Degree11

namespace E151Next

open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n))

/-- An outside vertex reached by a unique two-step path whose second
edge belongs to a triangle. -/
noncomputable def exceptional (u : Fin n) :=
  (singles G u).filter fun y => ∃ x ∈ N G u, G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z

private lemma exceptional_clique (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 1))
    (S : Finset (Fin n)) (sz : d + 1 ≤ S.card) :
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

private lemma exceptional_not_adj {u y : Fin n} (hy : y ∈ exceptional G u) : ¬ G.Adj u y :=
  (mem_filter.mp (mem_filter.mp hy).1).2.2.1

private lemma exceptional_unique {u y x w : Fin n} (hy : y ∈ exceptional G u)
    (xn : x ∈ N G u) (yx : G.Adj y x) (wn : w ∈ N G u) (yw : G.Adj y w) : x = w := by
  have hc : ((N G u).filter (G.Adj y)).card = 1 :=
    (mem_filter.mp (mem_filter.mp hy).1).2.2.2
  exact (card_le_one.mp hc.le) x (mem_filter.mpr ⟨xn,yx⟩) w (mem_filter.mpr ⟨wn,yw⟩)

private lemma exceptional_alone {u y : Fin n} (hy : y ∈ exceptional G u)
    {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q) (sub : q ⊆ insert y (N G u)) :
    False := by
  obtain ⟨x,xn,xy,t,xt,yt⟩ := (mem_filter.mp hy).2
  have yq : y ∈ q := by
    obtain ⟨a,ha,na⟩ := escapes_neighbor G u q hq
    rcases mem_insert.mp (sub ha) with rfl|an
    · exact ha
    exact (na ((memN G).mp an)).elim
  obtain ⟨a,ha,na⟩ := escapes_neighbor G t q hq
  have ay : a ≠ y := by rintro rfl; exact na yt.symm
  have an := (mem_insert.mp (sub ha)).resolve_left ay
  have eq := exceptional_unique G hy xn xy.symm an (hq.1.1 yq ha (Ne.symm ay))
  exact na (eq ▸ xt.symm)

/-- Two exceptional vertices are adjacent. If t is a common neighbour,
their unique witnesses coincide and are not adjacent to t. -/
private lemma exceptional_pair (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 2))
    (u : Fin n) (hd : (N G u).card = d) {y z : Fin n}
    (hy : y ∈ exceptional G u) (hz : z ∈ exceptional G u) (yz : y ≠ z) :
    G.Adj y z ∧ ∀ t, G.Adj y t → G.Adj z t →
      ∃ w ∈ N G u, G.Adj y w ∧ G.Adj z w ∧ ¬ G.Adj t w := by
  have yn : y ∉ N G u := fun h => exceptional_not_adj G hy ((memN G).mp h)
  have zn : z ∉ N G u := fun h => exceptional_not_adj G hz ((memN G).mp h)
  obtain ⟨q,hq,sub⟩ := exceptional_clique G (d := d+1) bad (insert y (insert z (N G u)))
    (by simp [yz,yn,zn,hd])
  have yq : y ∈ q := by
    by_contra hn
    apply exceptional_alone G hz hq
    intro a ha
    exact (mem_insert.mp (sub ha)).resolve_left (fun e => hn (e ▸ ha))
  have zq : z ∈ q := by
    by_contra hn
    apply exceptional_alone G hy hq
    intro a ha
    rcases mem_insert.mp (sub ha) with ay|an
    · exact mem_insert.mpr (Or.inl ay)
    exact mem_insert_of_mem ((mem_insert.mp an).resolve_left (fun e => hn (e ▸ ha)))
  refine ⟨hq.1.1 yq zq yz,?_⟩
  intro t yt zt
  obtain ⟨w,wq,tw⟩ := escapes_neighbor G t q hq
  have yw : y ≠ w := by rintro rfl; exact tw yt.symm
  have zw : z ≠ w := by rintro rfl; exact tw zt.symm
  have wn := (mem_insert.mp ((mem_insert.mp (sub wq)).resolve_left
    (Ne.symm yw))).resolve_left (Ne.symm zw)
  exact ⟨w,wn,hq.1.1 yq wq yw,hq.1.1 zq wq zw,tw⟩

/-- When the degree falls one short, at most two single paths can end
in triangular edges. Three such endpoints would form a triangle, and
each pair would force a common witness missing the third vertex. -/
theorem exceptional_general (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 2))
    (u : Fin n) (hd : (N G u).card = d) : (exceptional G u).card ≤ 2 := by
  by_cases h : (exceptional G u).card ≤ 1
  · omega
  obtain ⟨y,z,hy,hz,yz⟩ := one_lt_card_iff.mp (lt_of_not_ge h)
  have sub : exceptional G u ⊆ ({y,z} : Finset (Fin n)) := by
    intro t ht
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    have yt := exceptional_pair G bad u hd hy ht (Ne.symm hn.1)
    have zt := exceptional_pair G bad u hd hz ht (Ne.symm hn.2)
    have yz' := exceptional_pair G bad u hd hy hz yz
    obtain ⟨w,wn,yw,_,tw⟩ := yz'.2 t yt.1 zt.1
    obtain ⟨x,xn,yx,tx,_⟩ := yt.2 z yz'.1 zt.1.symm
    exact tw (exceptional_unique G hy xn yx wn yw ▸ tx)
  exact (card_le_card sub).trans (by simp [yz])

theorem exceptional_le_two (he : Erdos151.H n = 12)
    (fail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n)
    (u : Fin n) (hd : (N G u).card = 10) : (exceptional G u).card ≤ 2 := by
  rw [he] at fail
  exact exceptional_general G (d := 10) fail u hd

end E151Next

#print axioms E151Next.exceptional_le_two
