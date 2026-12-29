import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R1_H2_R1

/-!
# Deleting one vertex with many simultaneous redirects

For each vertex z of a minimum counterexample there is an *individual*
predecessor x blocking every unused exit through z. Every such exit must
return to x in exactly K-1 steps. Otherwise choose a replacement separately
for each in-neighbour, delete z, and keep outdegree r. A short closed walk
in the new graph cannot use even two of the new edges: between consecutive
redirects one gets a short closed walk through z in the old graph.

The split distinguishes the two-step return condition for directed
triangles from the exact general return length.
-/

-- Credit: @caolvchong218
namespace OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_opg_caccetta_haggkvist_conjecture
open Finset

-- Closed-walk extraction from @qtyan0721's R1 reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-caccetta-haggkvist-conjecture.R1.lean
theorem cycle_through_of_closed_walk {V : Type} (G : Digraph V)
    (hloop : ∀ v, ¬ G.Adj v v) (N : ℕ) (f : ℕ → V)
    (hN : 0 < N) (hclose : f N = f 0)
    (hstep : ∀ i < N, G.Adj (f i) (f (i + 1))) :
    ∃ k, k ≤ N ∧ 2 ≤ k ∧ ∃ c : Fin k → V, Function.Injective c ∧
      (∀ i, G.Adj (c i) (c (finRotate k i))) ∧ f 0 ∈ Set.range c := by
  classical
  induction N using Nat.strong_induction_on generalizing f with
  | h N ih =>
    by_cases hi : Function.Injective (fun i : Fin N => f i.val)
    · have htwo : 2 ≤ N := by
        by_contra hn
        have heq : N = 1 := by omega
        subst N
        exact hloop (f 0) (by simpa only [Nat.zero_add, hclose] using hstep 0 (by omega))
      refine ⟨N, le_rfl, htwo, (fun i => f i.val), hi, ?_, ⟨⟨0, hN⟩, rfl⟩⟩
      intro i
      have : NeZero N := ⟨by omega⟩
      rw [finRotate_apply]
      change G.Adj (f i.val) (f (↑(i + 1) : ℕ))
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < N by omega)]
      by_cases hlast : i.val + 1 = N
      · rw [hlast, Nat.mod_self, ← hclose]
        simpa only [hlast] using hstep i.val i.isLt
      · rw [Nat.mod_eq_of_lt (by omega)]
        exact hstep i.val i.isLt
    · obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hi
      have splice (a b : Fin N) (hab : a.val < b.val) (he : f a.val = f b.val) :
          ∃ k, k ≤ N ∧ 2 ≤ k ∧ ∃ c : Fin k → V, Function.Injective c ∧
            (∀ i, G.Adj (c i) (c (finRotate k i))) ∧ f 0 ∈ Set.range c := by
        let gap := b.val - a.val
        let M := N - gap
        have hgap : a.val + gap = b.val := by dsimp [gap]; omega
        have hM : M + gap = N := by dsimp [M, gap]; omega
        have haM : a.val < M := by omega
        have hlt : M < N := by omega
        let walk (t : ℕ) := if t ≤ a.val then f t else f (t + gap)
        have hstart : walk 0 = f 0 := by simp [walk]
        have hfinish : walk M = walk 0 := by
          simpa [walk, Nat.not_le.mpr haM, hM] using hclose
        have hwalk : ∀ t < M, G.Adj (walk t) (walk (t + 1)) := by
          intro t ht
          by_cases hpre : t + 1 ≤ a.val
          · simpa [walk, hpre, show t ≤ a.val by omega] using hstep t (by omega)
          · by_cases hat : t = a.val
            · subst t
              have hnext : a.val + 1 + gap = b.val + 1 := by omega
              simpa [walk, hnext, he] using hstep b.val b.isLt
            · have hpost : ¬ t ≤ a.val := by omega
              have hadd : t + 1 + gap = t + gap + 1 := by omega
              simpa [walk, hpre, hpost, hadd] using hstep (t + gap) (by omega)
        obtain ⟨k, hk, htwo, c, hi', hs, hv⟩ :=
          ih M hlt walk (by omega) hfinish hwalk
        exact ⟨k, hk.trans hlt.le, htwo, c, hi', hs, hstart ▸ hv⟩
      rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hij | hji
      · exact splice i j hij heq
      · exact splice j i hji heq.symm

/-- Every nonempty closed walk in a loopless digraph contains a simple directed cycle. -/
theorem cycle_of_closed_walk {V : Type} (G : Digraph V)
    (hloop : ∀ v, ¬ G.Adj v v) (N : ℕ) (f : ℕ → V)
    (hN : 0 < N) (hclose : f N = f 0)
    (hstep : ∀ i < N, G.Adj (f i) (f (i + 1))) :
    ∃ k, k ≤ N ∧ HasDirectedCycleOfLength G k := by
  obtain ⟨k, hk, ht, c, hi, hs, _⟩ := cycle_through_of_closed_walk G hloop N f hN hclose hstep
  exact ⟨k, hk, ht, c, hi, hs⟩

theorem reroute {V : Type} (A : V → V → Prop) (K : ℕ) (z : V) (f : V → V)
    (old : ∀ (m : ℕ) (w : ℕ → V), 0 < m → m ≤ K → w m = w 0 →
      (∀ i < m, A (w i) (w (i+1))) → False)
    (safe : ∀ x, A x z → A z (f x) ∧ ∀ (t : ℕ) (p : ℕ → V), t < K →
      p 0 = f x → p t = x → (∀ i < t, A (p i) (p (i+1))) → False)
    (m : ℕ) (w : ℕ → V) (pos : 0 < m) (le : m ≤ K) (cl : w m = w 0)
    (edges : ∀ i < m, A (w i) (w (i+1)) ∨
      (A (w i) z ∧ w (i+1) = f (w i))) : False := by
  classical
  -- Read the old edges from immediately after the last new edge around to the first.
  let S := (Finset.range m).filter fun i => ¬ A (w i) (w (i+1))
  by_cases non : S.Nonempty
  · let a := S.min' non
    let b := S.max' non
    have am : a ∈ S := S.min'_mem non
    have bm : b ∈ S := S.max'_mem non
    have ab : a ≤ b := S.min'_le b bm
    have bad (i : ℕ) (hi : i ∈ S) : i < m ∧ A (w i) z ∧ w (i+1) = f (w i) := by
      obtain ⟨range,miss⟩ := Finset.mem_filter.mp hi
      have ilt := Finset.mem_range.mp range
      exact ⟨ilt,(edges i ilt).resolve_left miss⟩
    obtain ⟨ha,az,_⟩ := bad a am
    obtain ⟨hb,bz,fb⟩ := bad b bm
    have plain (i : ℕ) (hi : i < m) (h : i < a ∨ b < i) : A (w i) (w (i+1)) := by
      by_contra no
      have mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,no⟩
      have h₁ : a ≤ i := S.min'_le i mem
      have h₂ : i ≤ b := S.le_max' i mem
      omega
    let t := m - (b+1) + a
    let p := fun i => if b+1+i < m then w (b+1+i) else w (b+1+i-m)
    have pre (i : ℕ) (hi : b+1+i ≤ m) : p i = w (b+1+i) := by
      rcases hi.lt_or_eq with h|h
      · simp [p,h]
      · simp [p,h,cl]
    have post (i : ℕ) (hi : m ≤ b+1+i) : p i = w (b+1+i-m) := by
      simp [p,not_lt.mpr hi]
    have first : p 0 = f (w b) := by
      rw [pre 0 (by omega),Nat.add_zero,fb]
    have last : p t = w a := by
      rw [post t (by omega),show b+1+t-m = a by omega]
    have path : ∀ i < t, A (p i) (p (i+1)) := by
      intro i hi
      by_cases h : b+1+i < m
      · rw [pre i (by omega),pre (i+1) (by omega)]
        exact plain _ h (Or.inr (by omega))
      · rw [post i (by omega),post (i+1) (by omega),
          show b+1+(i+1)-m = b+1+i-m+1 by omega]
        exact plain _ (by omega) (Or.inl (by omega))
    obtain ⟨start,avoid⟩ := safe (w b) bz
    rcases ab.eq_or_lt with h|h
    · exact avoid t p (by omega) first (by rw [last,h]) path
    -- Two different new edges give a short old closed walk through z.
    let q := fun i => if i = 0 ∨ t+2 ≤ i then z else p (i-1)
    have front : q 0 = z := by simp [q]
    have back : q (t+2) = z := by simp [q]
    have middle (i : ℕ) (hi : i ≤ t) : q (i+1) = p i := by
      simp [q,show ¬t+2 ≤ i+1 by omega]
    apply old (t+2) q (by omega) (by omega) (back.trans front.symm)
    intro i hi
    cases i with
    | zero => rw [front,middle 0 (by omega),first]; exact start
    | succ i =>
      rcases (show i ≤ t by omega).lt_or_eq with h'|h'
      · rw [middle i (by omega),middle (i+1) (by omega)]
        exact path i h'
      · subst i
        rw [middle t le_rfl,back,last]
        exact az
  · apply old m w pos le cl
    intro i hi
    by_contra no
    exact non ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,no⟩⟩

/-- Deleting z preserves regular outdegree whenever every predecessor has an
unused replacement in the out-neighbourhood of z. After deletion, even a
closed walk using several replacements is controlled by reroute. -/
theorem drop_vertex {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (K r : ℕ) (z : V) (hr : 0 < r) (reg : ∀ v, outdegree G v = r)
    (loop : ∀ v, ¬ G.Adj v v)
    (old : ∀ (m : ℕ) (w : ℕ → V), 0 < m → m ≤ K → w m = w 0 →
      (∀ i < m, G.Adj (w i) (w (i+1))) → False)
    (avail : ∀ x, G.Adj x z → ∃ y, G.Adj z y ∧ ¬ G.Adj x y ∧
      ∀ (t : ℕ) (p : ℕ → V), t < K → p 0 = y → p t = x →
        (∀ i < t, G.Adj (p i) (p (i+1))) → False) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (D : Digraph W)
        (_ : DecidableRel D.Adj), Fintype.card W < Fintype.card V ∧
        (∀ v, outdegree D v = r) ∧
        ∀ (m : ℕ) (w : ℕ → W), 0 < m → m ≤ K → w m = w 0 →
          (∀ i < m, D.Adj (w i) (w (i+1))) → False := by
  classical
  have choices (x : V) : ∃ y, G.Adj x z → G.Adj z y ∧ ¬ G.Adj x y ∧
      ∀ (t : ℕ) (p : ℕ → V), t < K → p 0 = y → p t = x →
        (∀ i < t, G.Adj (p i) (p (i+1))) → False := by
    by_cases e : G.Adj x z
    · obtain ⟨y,h⟩ := avail x e
      exact ⟨y,fun _ => h⟩
    exact ⟨z,fun h => (e h).elim⟩
  choose f hf using choices
  let W := {v : V // v ≠ z}
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (univ.filter (G.Adj z)).card from show 0 < outdegree G z by rw [reg]; exact hr)
  have yz : y ≠ z := fun eq => loop z (eq ▸ (mem_filter.mp hy).2)
  let D : Digraph W := ⟨fun x v => G.Adj x.val v.val ∨ G.Adj x.val z ∧ v.val = f x.val⟩
  let _ : DecidableRel D.Adj := fun x v =>
    inferInstanceAs (Decidable (G.Adj x.val v.val ∨ G.Adj x.val z ∧ v.val = f x.val))
  refine ⟨W,inferInstance,⟨⟨y,yz⟩⟩,D,inferInstance,
    Fintype.card_subtype_lt (x := z) (p := fun v => v ≠ z) (by simp),?_,?_⟩
  · intro v
    let emb : W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    let S := univ.filter (G.Adj v.val)
    have deg : S.card = r := reg v.val
    change (univ.filter (D.Adj v)).card = r
    rw [← card_map (f := emb)]
    by_cases vz : G.Adj v.val z
    · obtain ⟨zf,nf,_⟩ := hf v.val vz
      have fz : f v.val ≠ z := by intro e; rw [e] at zf; exact loop z zf
      have eq : (univ.filter (D.Adj v)).map emb = insert (f v.val) (S.erase z) := by
        ext b
        simp only [mem_map,mem_filter,mem_univ,true_and,mem_insert,mem_erase,S]
        constructor
        · rintro ⟨w,hw,rfl⟩
          exact Or.symm (hw.imp (fun e => ⟨w.property,e⟩) And.right)
        rintro (rfl|⟨ne,adj⟩)
        · exact ⟨⟨f v.val,fz⟩,.inr ⟨vz,rfl⟩,rfl⟩
        exact ⟨⟨b,ne⟩,.inl adj,rfl⟩
      have miss : f v.val ∉ S.erase z := fun h => nf (mem_filter.mp (mem_of_mem_erase h)).2
      rw [eq,card_insert_of_notMem miss,card_erase_add_one (mem_filter.mpr ⟨mem_univ _,vz⟩),deg]
    have eq : (univ.filter (D.Adj v)).map emb = S := by
      ext b
      simp only [mem_map,mem_filter,mem_univ,true_and,S]
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact hw.resolve_right (fun h => vz h.1)
      intro adj
      exact ⟨⟨b,fun e => vz (e ▸ adj)⟩,.inl adj,rfl⟩
    rw [eq,deg]
  · intro m w pos le cl ed
    exact reroute G.Adj K z f old (fun x hx => ⟨(hf x hx).1,(hf x hx).2.2⟩) m
      (fun i => (w i).val) pos le (congrArg Subtype.val cl) ed


theorem exact_return {V : Type} (A : V → V → Prop) (K : ℕ) (x z y : V)
    (xz : A x z) (zy : A z y)
    (old : ∀ (m : ℕ) (w : ℕ → V), 0 < m → m ≤ K → w m = w 0 →
      (∀ i < m, A (w i) (w (i+1))) → False)
    (t : ℕ) (p : ℕ → V) (lt : t < K) (start : p 0 = y) (last : p t = x)
    (edge : ∀ i < t, A (p i) (p (i+1))) : t = K-1 := by
  by_contra ne
  let w := fun i => if i = 0 ∨ i = t+2 then z else p (i-1)
  have head : w 0 = z := by simp [w]
  have tail : w (t+2) = z := by simp [w]
  have mid (i : ℕ) (h : i ≤ t) : w (i+1) = p i := by
    simp [w,show i ≠ t+1 by omega]
  apply old (t+2) w (by omega) (by omega) (tail.trans head.symm)
  intro i hi
  cases i with
  | zero => rw [head,mid 0 (by omega),start]; exact zy
  | succ i =>
    rcases (show i ≤ t by omega).lt_or_eq with h|h
    · rw [mid i h.le,mid (i+1) h]
      exact edge i h
    · subst i
      rw [mid t le_rfl,tail,last]
      exact xz

theorem triangle_return {V : Type} (A : V → V → Prop) (x y : V)
    (p : ℕ → V) (start : p 0 = y) (last : p 2 = x)
    (edge : ∀ i < 2, A (p i) (p (i+1))) : ∃ b, A y b ∧ A b x := by
  rw [← start,← last]
  exact ⟨p 1,edge 0 (by decide),edge 1 (by decide)⟩

/-- The graph is small enough to replace the sharp bound by a fixed K.
If deletion and rerouting cannot proceed, each vertex z has a predecessor x
such that every unused successor y of z must return to x in exactly K-1 steps. -/
theorem tight {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (K r : ℕ) (z : V) (hr : 0 < r) (reg : ∀ v, outdegree G v = r)
    (loop : ∀ v, ¬ G.Adj v v)
    (old : ∀ (m : ℕ) (w : ℕ → V), 0 < m → m ≤ K → w m = w 0 →
      (∀ i < m, G.Adj (w i) (w (i+1))) → False)
    (mini : ∀ (W : Type) [Fintype W] [Nonempty W] (D : Digraph W)
      [DecidableRel D.Adj], Fintype.card W < Fintype.card V → (∀ v, outdegree D v = r) →
      (∀ (m : ℕ) (w : ℕ → W), 0 < m → m ≤ K → w m = w 0 →
        (∀ i < m, D.Adj (w i) (w (i+1))) → False) → False) :
    ∃ x, G.Adj x z ∧ ∀ y, G.Adj z y → ¬ G.Adj x y →
      ∃ p : ℕ → V, p 0 = y ∧ p (K-1) = x ∧ ∀ i < K-1, G.Adj (p i) (p (i+1)) := by
  classical
  by_contra! bad
  have avail (x : V) (xz : G.Adj x z) :
      ∃ y, G.Adj z y ∧ ¬ G.Adj x y ∧
        ∀ (t : ℕ) (p : ℕ → V), t < K → p 0 = y → p t = x →
          (∀ i < t, G.Adj (p i) (p (i+1))) → False := by
    obtain ⟨y,zy,nxy,noback⟩ := bad x xz
    refine ⟨y,zy,nxy,?_⟩
    intro t p lt start last edge
    have e := exact_return G.Adj K x z y xz zy old t p lt start last edge
    subst t
    obtain ⟨i,hi,miss⟩ := noback p start last
    exact miss (edge i hi)
  obtain ⟨W,fW,nW,D,dD,lt,deg,clear⟩ := drop_vertex G K r z hr reg loop old avail
  exact @mini W fW nW D dD lt deg clear

/-- In the same minimum graph no proper forward-closed region is possible.
The subtype degree argument follows the earlier R2.H2.R1 reduction. -/
theorem connected {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (K r : ℕ) (reg : ∀ v, outdegree G v = r)
    (old : ∀ (m : ℕ) (w : ℕ → V), 0 < m → m ≤ K → w m = w 0 →
      (∀ i < m, G.Adj (w i) (w (i+1))) → False)
    (mini : ∀ (W : Type) [Fintype W] [Nonempty W] (D : Digraph W)
      [DecidableRel D.Adj], Fintype.card W < Fintype.card V → (∀ v, outdegree D v = r) →
      (∀ (m : ℕ) (w : ℕ → W), 0 < m → m ≤ K → w m = w 0 →
        (∀ i < m, D.Adj (w i) (w (i+1))) → False) → False)
    (u v : V) : Relation.ReflTransGen G.Adj u v := by
  classical
  by_contra miss
  let S : Set V := {x | Relation.ReflTransGen G.Adj u x}
  let W := ↥S
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Nonempty W := ⟨⟨u,Relation.ReflTransGen.refl⟩⟩
  let D : Digraph W := ⟨fun x y => G.Adj x.val y.val⟩
  let _ : DecidableRel D.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))
  let embed : W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have smaller : Fintype.card W < Fintype.card V := by
    apply Fintype.card_lt_of_injective_not_surjective embed embed.injective
    intro surj
    obtain ⟨x,hx⟩ := surj v
    exact miss (hx ▸ x.property)
  apply mini W D smaller
  · intro x
    have same : ((univ.filter (D.Adj x)).map embed) = univ.filter (G.Adj x.val) := by
      ext y
      simp only [mem_map,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ht
      intro hy
      exact ⟨⟨y,Relation.ReflTransGen.tail x.property hy⟩,hy,rfl⟩
    calc
      outdegree D x = outdegree G x.val := by simpa [outdegree] using congrArg Finset.card same
      _ = r := reg x.val
  intro m w pos le cl ed
  exact old m (fun i => (w i).val) pos le (congrArg Subtype.val cl) ed

/-- The directed-triangle case, restricted to a local covering condition:
for each z some incoming edge x → z has every unused successor of z
in the second in-neighbourhood of x. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (r : ℕ), 4 ≤ r → Fintype.card V ≤ 3*r →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ v, outdegree G v = r) →
    (∀ z, ∃ x, G.Adj x z ∧ ∀ y, G.Adj z y → ¬ G.Adj x y → ∃ b, G.Adj y b ∧ G.Adj b x) →
    HasDirectedCycleOfLength G 3

/-- For longer bounds, one incoming edge x → z at each z must work
simultaneously for all the unused exits y, with the exact return length. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (r K : ℕ), 4 ≤ r → 4 ≤ K → Fintype.card V ≤ K*r →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ v, outdegree G v = r) →
    (∀ z, ∃ x, G.Adj x z ∧ ∀ y, G.Adj z y → ¬ G.Adj x y →
      ∃ p : ℕ → V, p 0 = y ∧ p (K-1) = x ∧ ∀ i < K-1, G.Adj (p i) (p (i+1))) →
    ∃ m, m ≤ K ∧ HasDirectedCycleOfLength G m

theorem forbid {V : Type} (G : Digraph V) (K : ℕ)
    (old : ∀ (m : ℕ) (w : ℕ → V), 0 < m → m ≤ K → w m = w 0 →
      (∀ i < m, G.Adj (w i) (w (i+1))) → False)
    (m : ℕ) (le : m ≤ K) (cyc : HasDirectedCycleOfLength G m) : False := by
  obtain ⟨two,c,_,edges⟩ := cyc
  have : NeZero m := ⟨by omega⟩
  let w (i : ℕ) := if hi : i < m then c ⟨i,hi⟩ else c ⟨0,by omega⟩
  apply old m w (by omega) le
  · simp [w,show 0 < m by omega]
  intro i hi
  have edge := edges ⟨i,hi⟩
  unfold w
  rw [dif_pos hi]
  convert edge using 2
  rw [finRotate_apply]
  split
  next lt =>
    congr 1
    apply Fin.ext
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < m by omega)]
    exact (Nat.mod_eq_of_lt lt).symm
  next nlt =>
    congr 1
    apply Fin.ext
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < m by omega)]
    change 0 = (i+1)%m
    rw [show i+1=m by omega,Nat.mod_self]

theorem descend (h1 : H1) (h2 : H2) (K r : ℕ) (hr : 4 ≤ r) (hk : 3 ≤ K)
    (N : ℕ) (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (size : Fintype.card V = N) (bound : N ≤ K*r) (reg : ∀ v, outdegree G v = r)
    (old : ∀ (m : ℕ) (w : ℕ → V), 0 < m → m ≤ K → w m = w 0 →
      (∀ i < m, G.Adj (w i) (w (i+1))) → False) : False := by
  induction N using Nat.strong_induction_on generalizing V with
  | h N ih =>
    have mini (W : Type) [Fintype W] [Nonempty W] (D : Digraph W)
        [DecidableRel D.Adj] (lt : Fintype.card W < Fintype.card V) (eq : ∀ v, outdegree D v = r)
        (clear : ∀ (m : ℕ) (w : ℕ → W), 0 < m → m ≤ K → w m = w 0 →
          (∀ i < m, D.Adj (w i) (w (i+1))) → False) : False :=
      ih (Fintype.card W) (by omega) W D rfl (by omega) eq clear
    have ori (u v : V) (uv : G.Adj u v) (vu : G.Adj v u) : False := by
      apply old 2 (fun i => if i = 1 then v else u) (by decide) (by omega) rfl
      intro i hi
      rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
      · exact uv
      exact vu
    have loop (v : V) (e : G.Adj v v) : False := ori v v e e
    have conn := connected G K r reg old mini
    have cert (z : V) := tight G K r z (by omega) reg loop old mini
    by_cases small : K = 3
    · subst K
      apply forbid G 3 old 3 le_rfl
      apply h1 V G r hr (by omega) ori conn reg
      intro z
      obtain ⟨x,xz,back⟩ := cert z
      refine ⟨x,xz,?_⟩
      intro y zy no
      obtain ⟨p,start,last,edge⟩ := back y zy no
      exact triangle_return G.Adj x y p start last edge
    obtain ⟨m,le,cyc⟩ := h2 V G r K hr (by omega) (by omega) ori conn reg cert
    exact forbid G K old m le cyc

theorem finish (h1 : H1) (h2 : H2) (V : Type) [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (r : ℕ) (hr : 4 ≤ r)
    (ori : ∀ u v, G.Adj u v → ¬ G.Adj v u) (reg : ∀ v, outdegree G v = r)
    (hk : 3 ≤ ⌈(Fintype.card V : ℚ) / r⌉₊) :
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k := by
  let K := ⌈(Fintype.card V : ℚ) / r⌉₊
  have bound : Fintype.card V ≤ K * r := by
    have pos : 0 < (r : ℚ) := by exact_mod_cast (show 0 < r by omega)
    have a : (Fintype.card V : ℚ) ≤ (K : ℚ) * r :=
      (div_le_iff₀ pos).mp (Nat.le_ceil _)
    exact_mod_cast a
  by_contra! none
  apply descend h1 h2 K r hr hk (Fintype.card V) V G rfl bound reg
  intro m w pos le cl edge
  obtain ⟨k,kl,cyc⟩ := cycle_of_closed_walk G (fun v e => ori v v e e) m w pos cl edge
  exact none k (kl.trans le) cyc

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ r _ hr ori _ reg _ _ _ hk
  exact finish h1 h2 V G r hr ori reg hk

end OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1
