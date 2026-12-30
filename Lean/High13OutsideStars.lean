import High13TwoStars

namespace E151Next

open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (E : SimpleGraph (Fin n)) {U : Finset (Fin n)}


/-- The two stars may share leaves. It is enough to rule out an
active s-only neighbour at each shared active leaf. -/
theorem two_stars_custom (no : ¬ HasHit E) (A B : Finset (Fin n)) (s t : Fin n)
    (out : ∀ v ∉ U, N E v = ∅)
    (cover : ∀ x ∈ U, x ∉ ({s,t} : Finset (Fin n)) → x ∈ A ∪ B)
    (freeA : ∀ C, E.IsBigMaximalClique C → ¬ C ⊆ A)
    (freeB : ∀ C, E.IsBigMaximalClique C → ¬ C ⊆ B)
    (p q : Fin n → Prop)
    (hs : ∀ C, E.IsBigMaximalClique C → s ∈ C → ∃ x ∈ C, E.Adj s x ∧ p x)
    (ht : ∀ C, E.IsBigMaximalClique C → t ∈ C → ∃ x ∈ C, E.Adj t x ∧ q x)
    (safe : ∀ c, E.Adj s c → E.Adj t c → p c → q c →
      ∀ x, E.Adj s x → ¬ E.Adj t x → p x → ¬ E.Adj c x) : False := by
  let Z : Finset (Fin n) := {s,t}
  let take : Fin n → Fin n → Prop := fun a x =>
    (a = s ∧ E.Adj s x ∧ p x) ∨ (a = t ∧ E.Adj t x ∧ q x)
  have st : ¬ E.Adj s t := by
    intro edge
    have restrict {u v : Fin n} (uv : E.Adj u v) {C : Finset (Fin n)}
        (hC : E.IsBigMaximalClique C) (uc : u ∈ C) : ∃ x ∈ C, E.Adj u x ∧ ¬ E.Adj v x := by
      obtain ⟨x,xc,vx⟩ := escapes_neighbor E v C hC
      exact ⟨x,xc,hC.1.1 uc xc (fun e => vx (e ▸ uv.symm)),vx⟩
    let take' : Fin n → Fin n → Prop := fun a x =>
      E.Adj a x ∧ ((a = s ∧ ¬ E.Adj t x) ∨ (a = t ∧ ¬ E.Adj s x))
    apply no
    refine cut_with_stars E A B Z take' (fun _ _ h => h.1) ?_ ?_ ?_ out cover freeA freeB
    · intro a b x ha hb
      obtain ⟨ax,⟨aa,hu⟩|⟨aa,hu⟩⟩ := ha <;>
        obtain ⟨bx,⟨he,hv⟩|⟨he,hv⟩⟩ := hb <;> subst a <;> subst b
      · rfl
      · exact (hu bx).elim
      · exact (hv ax).elim
      rfl
    · intro a ha b hb c hc ab ac bc
      simp only [Z,mem_insert,mem_singleton] at ha hb hc
      have := ab.ne
      have := ac.ne
      have := bc.ne
      grind
    intro C hC a ac az
    simp only [Z,mem_insert,mem_singleton] at az
    rcases az with rfl|rfl
    · obtain ⟨x,xc,sx,tx⟩ := restrict edge hC ac
      exact ⟨x,xc,sx,Or.inr ⟨sx,Or.inl ⟨rfl,tx⟩⟩⟩
    obtain ⟨x,xc,tx,sx⟩ := restrict edge.symm hC ac
    exact ⟨x,xc,tx,Or.inr ⟨tx,Or.inr ⟨rfl,sx⟩⟩⟩
  apply no
  let F : SimpleGraph (Fin n) := {
    Adj := fun a b => E.Adj a b ∧ (a ∈ Z → b ∈ Z → False) ∧ (a ∈ Z → b ∉ Z → take a b) ∧
      (b ∈ Z → a ∉ Z → take b a) ∧ (a ∉ Z → b ∉ Z →
        (¬ (a ∈ A ↔ b ∈ A)) ∧ ¬ ∃ z, take z a ∧ take z b)
    symm := ⟨by
      rintro a b ⟨e,k,h,g,o⟩
      refine ⟨e.symm,fun h g => k g h,g,h,?_⟩
      intro hb ha
      obtain ⟨d,f⟩ := o ha hb
      refine ⟨fun i => d i.symm,?_⟩
      rintro ⟨z,u,v⟩
      exact f ⟨z,v,u⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have center {a b c : Fin n} (ha : a ∈ Z)
      (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c) : False := by
    have hb : b ∉ Z := ab.2.1 ha
    have hc : c ∉ Z := ac.2.1 ha
    exact (bc.2.2.2.2 hb hc).2 ⟨a,ab.2.2.1 ha hb,ac.2.2.1 ha hc⟩
  refine ⟨F,?_,?_⟩
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    by_cases ha : a ∈ Z
    · exact center ha ab ac bc
    by_cases hb : b ∈ Z
    · exact center hb ab.symm bc ac
    by_cases hc : c ∈ Z
    · exact center hc ac.symm bc.symm ab
    have i := (ab.2.2.2.2 ha hb).1
    have j := (ac.2.2.2.2 ha hc).1
    have k := (bc.2.2.2.2 hb hc).1
    clear ab ac bc
    tauto
  · intro q hq
    by_contra miss
    have away (x : Fin n) (xq : x ∈ q) : x ∉ Z := by
      intro hx
      have obtainLeaf : ∃ y ∈ q, E.Adj x y ∧ take x y := by
        simp only [Z,mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl
        · obtain ⟨y,yq,xy,hy⟩ := hs q hq xq
          exact ⟨y,yq,xy,Or.inl ⟨rfl,xy,hy⟩⟩
        obtain ⟨y,yq,xy,hy⟩ := ht q hq xq
        exact ⟨y,yq,xy,Or.inr ⟨rfl,xy,hy⟩⟩
      obtain ⟨y,yq,xy,hy⟩ := obtainLeaf
      have yo : y ∉ Z := by
        intro hyz
        simp only [Z,mem_insert,mem_singleton] at hx hyz
        rcases hx with hx|hx <;> rcases hyz with hyz|hyz <;> subst x <;> subst y
        · exact xy.ne rfl
        · exact st xy
        · exact st xy.symm
        · exact xy.ne rfl
      exact miss ⟨x,xq,y,yq,xy,fun _ g => yo g,fun _ _ => hy,
        fun h _ => (yo h).elim,fun nx _ => (nx hx).elim⟩
    have sub : q ⊆ A ∪ B := by
      intro x xq
      apply cover x _ (away x xq)
      by_contra hx
      have pos : (q.erase x).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem xq]
        have := hq.2
        omega
      obtain ⟨y,hy⟩ := pos
      obtain ⟨yx,yq⟩ := mem_erase.mp hy
      have mem := (memN E).mpr (hq.1.1 xq yq (Ne.symm yx))
      rw [out x hx] at mem
      exact notMem_empty _ mem
    have cross {x y : Fin n} (hx : x ∈ q) (hy : y ∈ q)
        (d : ¬ (x ∈ A ↔ y ∈ A)) : ∃ z, take z x ∧ take z y := by
      by_contra diff
      have ne : x ≠ y := by rintro rfl; exact d Iff.rfl
      exact miss ⟨x,hx,y,hy,hq.1.1 hx hy ne,fun h _ => (away x hx h).elim,fun h _ => (away x hx h).elim,
        fun h _ => (away y hy h).elim,fun _ _ => ⟨d,diff⟩⟩
    obtain ⟨x,xq,tx⟩ := escapes_neighbor E t q hq
    obtain ⟨y,yq,sy⟩ := escapes_neighbor E s q hq
    have same : x ∈ A ↔ y ∈ A := by
      by_contra diff
      obtain ⟨a,ax,ay⟩ := cross xq yq diff
      rcases ax with ⟨rfl,_,_⟩|⟨rfl,atx,_⟩
      · rcases ay with ⟨_,asy,_⟩|⟨e,aty,_⟩
        · exact sy asy
        exact sy (e.symm ▸ aty)
      exact tx atx
    have diff : ∃ c ∈ q, ¬ (c ∈ A ↔ x ∈ A) := by
      by_contra! all
      by_cases xa : x ∈ A
      · exact freeA q hq (fun c hc => (all c hc).mpr xa)
      exact freeB q hq (fun c hc =>
        (mem_union.mp (sub hc)).resolve_left (fun ca => xa ((all c hc).mp ca)))
    obtain ⟨c,cq,cx⟩ := diff
    obtain ⟨a,ac,ax⟩ := cross cq xq cx
    obtain ⟨b,bc,by'⟩ := cross cq yq (fun e => cx (e.trans same.symm))
    have sx : E.Adj s x ∧ p x := (ax.resolve_right (fun f => tx f.2.1)).2
    have ae : a = s := (ax.resolve_right (fun f => tx f.2.1)).1
    have be : b = t := (by'.resolve_left (fun f => sy f.2.1)).1
    have stne : s ≠ t := fun e => tx (e ▸ sx.1)
    have sc := (ac.resolve_right (fun f => stne (ae.symm.trans f.1))).2
    have tc := (bc.resolve_left (fun f => stne (f.1.symm.trans be))).2
    exact safe c sc.1 tc.1 sc.2 tc.2 x sx.1 tx sx.2
      (hq.1.1 cq xq (fun e => cx (by rw [e])))

end E151Next
#print axioms E151Next.two_stars_custom
