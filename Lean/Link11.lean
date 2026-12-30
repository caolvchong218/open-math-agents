import Erdos151Through46

namespace E151Bounded.Link11

open SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G R : SimpleGraph (Fin n))

/-- A link that cannot be extended over its centre. -/
def Blocked (S : Finset (Fin n)) : Prop :=
  ¬ ∃ A ⊆ S, R.IsIndepSet (A : Set (Fin n)) ∧
    ∀ q : Finset (Fin n), q.Nonempty →
      Maximal (fun t : Finset (Fin n) => t ⊆ S ∧ G.IsClique (t : Set (Fin n))) q →
      (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y

/-- The middle vertex of an induced path with edges of opposite colours. -/
def Mixed (S : Finset (Fin n)) (z : Fin n) : Prop :=
  ∃ w ∈ S, R.Adj z w ∧ ∃ y ∈ S, G.Adj z y ∧ ¬ R.Adj z y ∧ ¬ G.Adj w y

/-- Any vertex outside all induced mixed paths as middle vertex can be peeled.
If a chosen red neighbour prevents selecting z, a maximal clique through z
without red edges would extend by that neighbour. -/
lemma erase (sub : R ≤ G) (S : Finset (Fin n)) (blk : Blocked G R S)
    (z : Fin n) (hz : z ∈ S) (bad : ¬ Mixed G R S z) :
    Blocked G R (S.erase z) := by
  rintro ⟨A,ha,hi,hit⟩
  have ha' : A ⊆ S := ha.trans (erase_subset _ _)
  obtain ⟨B,hb,hab,hbi,hzB⟩ : ∃ B ⊆ S, A ⊆ B ∧ R.IsIndepSet (B : Set (Fin n)) ∧
      (z ∈ B ∨ ∃ w ∈ A, R.Adj z w) := by
    by_cases red : ∃ w ∈ A, R.Adj z w
    · exact ⟨A,ha',Subset.rfl,hi,Or.inr red⟩
    refine ⟨insert z A,insert_subset hz ha',subset_insert _ _,?_,Or.inl (mem_insert_self _ _)⟩
    intro x hx y hy hxy hadj
    rcases mem_insert.mp hx with rfl | hxa
    · rcases mem_insert.mp hy with rfl | hya
      · exact hxy rfl
      · exact red ⟨y,hya,hadj⟩
    · rcases mem_insert.mp hy with rfl | hya
      · exact red ⟨x,hxa,hadj.symm⟩
      · exact hi hxa hya hxy hadj
  apply blk
  refine ⟨B,hb,hbi,?_⟩
  intro q hq hm
  by_cases he : z ∈ q
  · rcases hzB with h | ⟨w,hw,hr⟩
    · exact Or.inl ⟨z,he,h⟩
    right
    by_contra noRed
    have hiw : G.IsClique ((insert w q : Finset (Fin n)) : Set (Fin n)) := by
      rw [coe_insert]
      apply hm.1.2.insert
      intro y hy _
      by_cases hyz : z = y
      · subst y
        exact (sub hr).symm
      by_contra hwy
      exact bad ⟨w,ha' hw,hr,y,hm.1.1 hy,hm.1.2 he hy hyz,
        fun r => noRed ⟨z,he,y,hy,r⟩,hwy⟩
    have hwq : w ∈ q := hm.2 ⟨insert_subset (ha' hw) hm.1.1,hiw⟩
      (subset_insert _ _) (mem_insert_self _ _)
    exact noRed ⟨z,he,w,hwq,hr⟩
  · have hm' : Maximal (fun t : Finset (Fin n) =>
        t ⊆ S.erase z ∧ G.IsClique (t : Set (Fin n))) q := by
      refine ⟨⟨?_,hm.1.2⟩,?_⟩
      · intro x hx
        exact mem_erase.mpr ⟨fun h => he (h ▸ hx),hm.1.1 hx⟩
      · intro t ht hqt
        exact hm.2 ⟨ht.1.trans (erase_subset _ _),ht.2⟩ hqt
    rcases hit q hq hm' with ⟨x,hx,hA⟩ | hr
    · exact Or.inl ⟨x,hx,hab hA⟩
    · exact Or.inr hr

lemma mixed_degree (sub : R ≤ G) {S : Finset (Fin n)} {z : Fin n}
    (mix : Mixed G R S z) : 2 ≤ (S.filter (G.Adj z)).card := by
  obtain ⟨w,hw,hr,y,hy,hg,hn,_⟩ := mix
  have ne : w ≠ y := by rintro rfl; exact hn hr
  by_contra! small
  exact ne ((card_le_one.mp (show (S.filter (G.Adj z)).card ≤ 1 by omega))
    w (mem_filter.mpr ⟨hw,sub hr⟩) y (mem_filter.mpr ⟨hy,hg⟩))

/-- Every obstruction contains a blocked induced subgraph on at least eight
vertices, each the middle of an induced path with one red and one blue edge. -/
theorem mixed_core (sub : R ≤ G) (tf : R.CliqueFree 3)
    (S : Finset (Fin n)) (blk : Blocked G R S) :
    ∃ K ⊆ S, Blocked G R K ∧ 8 ≤ K.card ∧ ∀ z ∈ K, Mixed G R K z := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hm : ∀ z ∈ S, Mixed G R S z
    · refine ⟨S,Subset.rfl,blk,?_,hm⟩
      by_contra! hs
      exact blk (sevenExtension n G R S sub tf
        ((card_le_card (filter_subset _ _)).trans (by omega)))
    push Not at hm
    obtain ⟨z,hz,hbad⟩ := hm
    obtain ⟨K,hK,rest⟩ := ih (S.erase z) (erase_ssubset hz)
      (erase G R sub S blk z hz hbad)
    exact ⟨K,hK.trans (erase_subset _ _),rest⟩

/-- With at most eight active vertices, all of them satisfy the local
mixed-path condition. No upper bound on the degree sum is required. -/
theorem active_eight (sub : R ≤ G) (tf : R.CliqueFree 3)
    (S : Finset (Fin n)) (blk : Blocked G R S)
    (bound : (S.filter (fun x => ∃ y ∈ S, G.Adj x y)).card ≤ 8) :
    ∀ z ∈ S, (∃ y ∈ S, G.Adj z y) →
      Mixed G R S z ∧ 2 ≤ (S.filter (G.Adj z)).card := by
  obtain ⟨K,hK,_,hc,hm⟩ := mixed_core G R sub tf S blk
  have eq : K = S.filter (fun x => ∃ y ∈ S, G.Adj x y) := by
    refine eq_of_subset_of_card_le ?_ (bound.trans hc)
    intro x hx
    obtain ⟨w,hw,hr,_⟩ := hm x hx
    exact mem_filter.mpr ⟨hK hx,w,hK hw,sub hr⟩
  intro z hz active
  have hzk : z ∈ K := eq.symm ▸ (show z ∈ S.filter (fun x => ∃ y ∈ S, G.Adj x y) from
    mem_filter.mpr ⟨hz,active⟩)
  have mix : Mixed G R S z := by
    obtain ⟨w,hw,hr,y,hy,rest⟩ := hm z hzk
    exact ⟨w,hK hw,hr,y,hK hy,rest⟩
  exact ⟨mix,mixed_degree G R sub mix⟩

private lemma pick_unit (K : Finset (Fin n)) (f : Fin n → ℕ)
    (h : 1 ≤ ∑ x ∈ K, f x) : ∃ a ∈ K, 1 ≤ f a := by
  by_contra! fail
  have : ∑ x ∈ K, f x = 0 :=
    sum_eq_zero (fun x hx => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (fail x hx)))
  omega

private lemma pick_two (K : Finset (Fin n)) (f : Fin n → ℕ)
    (h : 2 ≤ ∑ x ∈ K, f x) :
    ∃ a ∈ K, ∃ b ∈ K, ∀ x, (if x = a then 1 else 0) + (if x = b then 1 else 0) ≤ f x := by
  obtain ⟨a,ha,fa⟩ := pick_unit K f (by omega)
  let g := fun x => f x - (if x = a then 1 else 0)
  have fe (x : Fin n) : f x = g x + (if x = a then 1 else 0) := by
    unfold g
    by_cases hx : x = a
    · subst x
      simp only [if_true]
      omega
    simp [hx]
  have hsum : ∑ x ∈ K, f x = (∑ x ∈ K, g x) + 1 := by
    calc
      _ = ∑ x ∈ K, (g x + (if x = a then 1 else 0)) := sum_congr rfl fun x _ => fe x
      _ = _ := by simp [sum_add_distrib,ha]
  obtain ⟨b,hb,gb⟩ := pick_unit K g (by omega)
  refine ⟨a,ha,b,hb,fun x => ?_⟩
  rw [fe x]
  by_cases hxb : x = b
  · subst x
    simp only [if_true]
    omega
  simp [hxb]

/-- The two extra incidences can be charged to vertices within the
mixed core itself. The two designated vertices may coincide. -/
theorem core_charges (sub : R ≤ G) (tf : R.CliqueFree 3)
    (S : Finset (Fin n)) (blk : Blocked G R S) :
    ∃ K ⊆ S, Blocked G R K ∧ 8 ≤ K.card ∧ (∀ z ∈ K, Mixed G R K z) ∧
      ∃ a ∈ K, ∃ b ∈ K, ∀ x ∈ K,
        2 + ((if x = a then 1 else 0) + (if x = b then 1 else 0)) ≤
          (K.filter (G.Adj x)).card := by
  obtain ⟨K,hK,hb,hc,hm⟩ := mixed_core G R sub tf S blk
  obtain ⟨a,ha,b,hb',he⟩ := pick_two K (fun x => (K.filter (G.Adj x)).card - 2)
    (link_excess_of_obstruction G R K sub hb)
  refine ⟨K,hK,hb,hc,hm,a,ha,b,hb',?_⟩
  intro x hx
  have := mixed_degree G R sub (hm x hx)
  have h := he x
  omega

/-- Sharp degree profile at the bound 18. Even in a larger ambient link T,
there are exactly eight nonisolated vertices. They form a blocked mixed core,
and their degrees are either 4,2,...,2 or 3,3,2,...,2. -/
theorem critical_profile (sub : R ≤ G) (tf : R.CliqueFree 3)
    {S T : Finset (Fin n)} (st : S ⊆ T) (blk : Blocked G R S)
    (tight : ∑ x ∈ T, (T.filter (G.Adj x)).card ≤ 18) :
    ∃ K ⊆ S, Blocked G R K ∧ K.card = 8 ∧ (∀ z ∈ K, Mixed G R K z) ∧
      K = T.filter (fun x => ∃ y ∈ T, G.Adj x y) ∧
      ∃ a ∈ K, ∃ b ∈ K, ∀ x ∈ T, (T.filter (G.Adj x)).card =
        (if x ∈ K then 2 else 0) + ((if x = a then 1 else 0) + (if x = b then 1 else 0)) := by
  obtain ⟨K,hK,hb,hc,hm,a,ha,b,hb',he⟩ := core_charges G R sub tf S blk
  have kt := hK.trans st
  let f (x : Fin n) : ℕ := (if x ∈ K then 2 else 0) +
    ((if x = a then 1 else 0) + (if x = b then 1 else 0))
  have le (x : Fin n) (_ : x ∈ T) : f x ≤ (T.filter (G.Adj x)).card := by
    by_cases hx : x ∈ K
    · simp only [f,if_pos hx]
      exact (he x hx).trans (card_le_card (filter_subset_filter _ kt))
    have na : x ≠ a := by rintro rfl; exact hx ha
    have nb : x ≠ b := by rintro rfl; exact hx hb'
    simp [f,hx,na,nb]
  have eq : ∑ x ∈ T, f x = K.card * 2 + 2 := by
    have e : T.filter (· ∈ K) = K := by
      ext x
      exact mem_filter.trans ⟨fun h => h.2,fun hx => ⟨kt hx,hx⟩⟩
    simp only [f,sum_add_distrib]
    rw [← sum_filter,e]
    simp [kt ha,kt hb']
  have ub := (sum_le_sum le).trans tight
  have point (x : Fin n) (hx : x ∈ T) : (T.filter (G.Adj x)).card = f x := by
    by_contra ne
    have strict := sum_lt_sum le ⟨x,hx,lt_of_le_of_ne (le x hx) (Ne.symm ne)⟩
    omega
  refine ⟨K,hK,hb,by omega,hm,?_,a,ha,b,hb',point⟩
  ext x
  constructor
  · intro hx
    obtain ⟨w,hw,hr,_⟩ := hm x hx
    exact mem_filter.mpr ⟨kt hx,w,kt hw,sub hr⟩
  · intro hx
    obtain ⟨hxt,y,hy,hxy⟩ := mem_filter.mp hx
    have pos : 0 < (T.filter (G.Adj x)).card :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hxy⟩⟩
    by_contra h
    have na : x ≠ a := by rintro rfl; exact h ha
    have nb : x ≠ b := by rintro rfl; exact h hb'
    rw [point x hxt] at pos
    simp [f,h,na,nb] at pos

/-- A triangle in the ambient link forces strictly more than 18 incidences.
Every triangle vertex would have degree at least three, but the critical
profile permits only two vertices of degree above two. -/
theorem triangle_excess (sub : R ≤ G) (tf : R.CliqueFree 3)
    {S T : Finset (Fin n)} (st : S ⊆ T) (blk : Blocked G R S)
    {x y z : Fin n} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    18 < ∑ v ∈ T, (T.filter (G.Adj v)).card := by
  by_contra! tight
  obtain ⟨K,hK,_,_,hm,active,a,_,b,_,hp⟩ := critical_profile G R sub tf st blk tight
  have kt := hK.trans st
  have heavy {i j k : Fin n} (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T)
      (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k) : i = a ∨ i = b := by
    have hiK : i ∈ K := by rw [active]; exact mem_filter.mpr ⟨hi,j,hj,ij⟩
    by_contra! hh
    have deg : (T.filter (G.Adj i)).card = 2 := by
      rw [hp i hi]
      simp [hiK,hh.1,hh.2]
    have pair : ({j,k} : Finset (Fin n)) = T.filter (G.Adj i) := by
      refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hj,ij⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hk,ik⟩))) ?_
      simp [deg,jk.ne]
    have cl : G.IsClique ((T.filter (G.Adj i)) : Set (Fin n)) := by
      rw [← pair,coe_insert,coe_singleton]
      exact isClique_pair.mpr (fun _ => jk)
    obtain ⟨w,hw,hr,v,hv,hg,hn,hno⟩ := hm i hiK
    have ne : w ≠ v := by rintro rfl; exact hn hr
    exact hno (cl (mem_filter.mpr ⟨kt hw,sub hr⟩) (mem_filter.mpr ⟨kt hv,hg⟩) ne)
  have tx := heavy hx hy hz xy xz yz
  have ty := heavy hy hx hz xy.symm yz xz
  have tz := heavy hz hx hy xz.symm yz.symm xy
  have nxy := xy.ne
  have nxz := xz.ne
  have nyz := yz.ne
  grind

/-- At a vertex where the obstructed-link bound is attained, the full
neighbourhood contains no triangle, even outside the original core U. -/
theorem critical_no_triangle {n : ℕ} (G R : SimpleGraph (Fin n)) (u : Fin n)
    (U : Finset (Fin n)) (sub : R ≤ G) (tf : R.CliqueFree 3)
    (blocked : Blocked G R (U.filter (G.Adj u)))
    (tight : ∑ x ∈ N G u, c G u x = 18)
    {x y z : Fin n} (hx : x ∈ N G u) (hy : y ∈ N G u) (hz : z ∈ N G u)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  have st : U.filter (G.Adj u) ⊆ N G u := filter_subset_filter _ (subset_univ _)
  exact (triangle_excess G R sub tf st blocked hx hy hz xy xz yz).not_ge tight.le

end E151Bounded.Link11
