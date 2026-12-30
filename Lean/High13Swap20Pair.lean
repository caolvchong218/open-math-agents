import High13Swap20Color
import High13OutsideStars

namespace E151Next
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical
variable {n : ℕ} (E : SimpleGraph (Fin n)) {U : Finset (Fin n)}

lemma split_small_color (S : Finset (Fin n)) (small : S.card ≤ 4) :
    ∃ p : Fin n → Prop, ∀ q : Finset (Fin n),
      Maximal (fun r : Finset (Fin n) => r ⊆ S ∧ E.IsClique (r : Set (Fin n))) q →
        (q.Nonempty → ∃ x ∈ q, p x) ∧ (2 ≤ q.card → ∃ x ∈ q, ¬ p x) := by
  obtain ⟨a,col⟩ := small_color E S small
  refine ⟨fun x => a x ∨ ∀ y ∈ S, ¬ E.Adj x y,?_⟩
  intro q mx
  constructor
  · intro ne
    by_cases b : 2 ≤ q.card
    · obtain ⟨x,xq,ax⟩ := (col q b mx).1
      exact ⟨x,xq,Or.inl ax⟩
    obtain ⟨x,xq⟩ := ne
    refine ⟨x,xq,Or.inr ?_⟩
    intro y hy xy
    have sub : ({x,y} : Finset (Fin n)) ⊆ S :=
      insert_subset (mx.1.1 xq) (singleton_subset_iff.mpr hy)
    have cl : E.IsClique (↑({x,y} : Finset (Fin n)) : Set (Fin n)) := by
      intro i hi j hj ij
      simp only [mem_coe,mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact (ij rfl).elim
      · exact xy
      · exact xy.symm
      exact (ij rfl).elim
    have inc : q ⊆ ({x,y} : Finset (Fin n)) := by
      intro z zq
      exact mem_insert.mpr (Or.inl (card_le_one.mp (by omega : q.card ≤ 1) z zq x xq))
    have yq := mx.2 ⟨sub,cl⟩ inc (show y ∈ ({x,y} : Finset (Fin n)) by simp)
    exact b (one_lt_card_iff.mpr ⟨x,y,xq,yq,xy.ne⟩)
  intro big
  obtain ⟨x,xq,miss⟩ := (col q big mx).2
  obtain ⟨y,ym⟩ := card_pos.mp (show 0 < (q.erase x).card by rw [card_erase_of_mem xq]; omega)
  obtain ⟨yx,yq⟩ := mem_erase.mp ym
  exact ⟨x,xq,fun e => e.elim miss (fun h => h y (mx.1.1 yq) (mx.1.2 xq yq yx.symm))⟩

lemma maximal_rest {S q W : Finset (Fin n)} (hq : E.IsBigMaximalClique q)
    (sub : q \ W ⊆ S) (adj : ∀ x ∈ S, ∀ w ∈ W, E.Adj x w) :
    Maximal (fun r : Finset (Fin n) => r ⊆ S ∧ E.IsClique (r : Set (Fin n))) (q \ W) := by
  refine ⟨⟨sub,fun _ ha _ hb ab => hq.1.1 (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 ab⟩,?_⟩
  intro t ht inc x xt
  have xs := ht.1 xt
  have not : x ∉ W := fun h => (adj x xs x h).ne rfl
  refine mem_sdiff.mpr ⟨?_,not⟩
  by_contra miss
  obtain ⟨y,yq,xy⟩ := escapes_neighbor E x q hq
  by_cases yw : y ∈ W
  · exact xy (adj x xs y yw)
  exact xy (ht.2 xt (inc (mem_sdiff.mpr ⟨yq,yw⟩)) (fun e => miss (e.symm ▸ yq)))

lemma star_pair_colored
    (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (A B : Finset (Fin n)) (s t : Fin n)
    (out : ∀ v ∉ U, N E v = ∅)
    (cover : ∀ x ∈ U, x ∉ ({s,t} : Finset (Fin n)) → x ∈ A ∪ B)
    (freeA : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ A)
    (freeB : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ B)
    {x y : Fin n} (sx : E.Adj s x) (tx : ¬ E.Adj t x)
    (sy : E.Adj s y) (ty : ¬ E.Adj t y)
    (solo : ∀ z, E.Adj s z → ¬ E.Adj t z → E.Adj y z → False)
    (all : ∀ z, E.Adj s z → ¬ E.Adj t z → z ≠ x → z ≠ y → E.Adj x z)
    (small : ((N E s ∩ N E t) ∩ (N E x ∩ N E y)).card ≤ 4) : False := by
  let S := (N E s ∩ N E t) ∩ (N E x ∩ N E y)
  have parts (z : Fin n) (hz : z ∈ S) : E.Adj s z ∧ E.Adj t z ∧ E.Adj x z ∧ E.Adj y z := by
    simp only [S,mem_inter,memN] at hz
    exact ⟨hz.1.1,hz.1.2,hz.2⟩
  obtain ⟨p,hp⟩ := split_small_color E S small
  refine two_stars_custom E no A B s t out cover freeA freeB
    (fun c => c = x ∨ (E.Adj t c ∧ ¬ E.Adj x c) ∨ c ∈ S ∧ p c)
    (fun c => ¬ (c ∈ S ∧ p c)) ?_ ?_ ?_
  · intro q hq sq
    by_contra miss
    have avoid (z : Fin n) (zq : z ∈ q) (sz : E.Adj s z) (zy : z ≠ y) : E.Adj x z := by
      by_cases tz : E.Adj t z
      · by_contra n
        exact miss ⟨z,zq,sz,Or.inr (Or.inl ⟨tz,n⟩)⟩
      exact all z sz tz (fun e => miss ⟨z,zq,sz,Or.inl e⟩) zy
    have yq : y ∈ q := by
      obtain ⟨z,zq,xz⟩ := escapes_neighbor E x q hq
      have zs : z ≠ s := fun e => xz (e.symm ▸ sx.symm)
      by_contra n
      exact xz (avoid z zq (hq.1.1 sq zq zs.symm) (fun e => n (e ▸ zq)))
    let W : Finset (Fin n) := {s,y}
    have inc : q \ W ⊆ S := by
      intro z hz
      obtain ⟨zq,zw⟩ := mem_sdiff.mp hz
      simp only [W,mem_insert,mem_singleton,not_or] at zw
      have sz := hq.1.1 sq zq (Ne.symm zw.1)
      have yz := hq.1.1 yq zq (Ne.symm zw.2)
      have tz : E.Adj t z := by by_contra n; exact solo z sz n yz
      simp only [S,mem_inter,memN]
      exact ⟨⟨sz,tz⟩,avoid z zq sz zw.2,yz⟩
    have mc := maximal_rest E hq inc (by
      intro z hz w hw
      have h := parts z hz
      simp only [W,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl
      · exact h.1.symm
      exact h.2.2.2.symm)
    obtain ⟨z,zq,sz,yz⟩ := Dense.third E no minimal hq sq yq sy.ne
    have ne : (q \ W).Nonempty := ⟨z,mem_sdiff.mpr ⟨zq,by simp [W,sz.symm,yz.symm]⟩⟩
    obtain ⟨a,am,ap⟩ := (hp _ mc).1 ne
    exact miss ⟨a,(mem_sdiff.mp am).1,(parts a (inc am)).1,Or.inr (Or.inr ⟨inc am,ap⟩)⟩
  · intro q hq tq
    by_contra miss
    have yes (z : Fin n) (hz : z ∈ q \ {t}) : z ∈ S ∧ p z := by
      obtain ⟨zq,no⟩ := mem_sdiff.mp hz
      have ne : t ≠ z := fun e => no (by simp [e])
      by_contra n
      exact miss ⟨z,zq,hq.1.1 tq zq ne,n⟩
    have mc := maximal_rest E hq (S := S) (W := {t}) (fun z hz => (yes z hz).1)
      (fun z hz w hw => (mem_singleton.mp hw).symm ▸ (parts z hz).2.1.symm)
    have pos : (q.erase t).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem tq]
      have := hq.2
      omega
    obtain ⟨a,am⟩ := pos
    obtain ⟨at',aq⟩ := mem_erase.mp am
    obtain ⟨b,bq,tb,ab⟩ := Dense.third E no minimal hq tq aq at'.symm
    have big : 2 ≤ (q \ {t}).card := one_lt_card_iff.mpr
      ⟨a,b,mem_sdiff.mpr ⟨aq,by simp [at']⟩,mem_sdiff.mpr ⟨bq,by simp [tb.symm]⟩,ab⟩
    obtain ⟨z,zm,pz⟩ := (hp _ mc).2 big
    exact pz (yes z zm).2
  intro c _ tc pc qc z _ tz pz cz
  have zx : z = x := by
    rcases pz with e|⟨tz',_⟩|⟨m,_⟩
    · exact e
    · exact (tz tz').elim
    exact (tz (parts z m).2.1).elim
  subst z
  rcases pc with e|⟨_,n⟩|m
  · exact tx (e ▸ tc)
  · exact n cz.symm
  exact qc m

end E151Next
#print axioms E151Next.split_small_color
