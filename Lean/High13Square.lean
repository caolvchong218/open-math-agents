import High13Dense
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace E151Next.Dense
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical
variable {n : ℕ} (E : SimpleGraph (Fin n))

/-- Prescribe a nonnegative triangle sum only in the open neighbourhood of x.
Every maximal clique contains a vertex outside this neighbourhood. -/
noncomputable def target (x : Fin n) (t : ↥(E.cliqueFinset 3)) : ℚ :=
  if ∀ v ∈ t.val, E.Adj x v then 2 else 0

lemma prescribed (x : Fin n) (w : ↥E.edgeFinset → ℚ) (hw : triMap E w = target E x)
    {a b c : Fin n} (ab : E.Adj a b) (ac : E.Adj a c) (bc : E.Adj b c) :
    0 ≤ val E w a b + val E w a c + val E w b c ∧
      (¬ E.Adj x a ∨ ¬ E.Adj x b ∨ ¬ E.Adj x c →
       val E w a b + val E w a c + val E w b c = 0) := by
  let t : ↥(E.cliqueFinset 3) := ⟨{a,b,c},mem_cliqueFinset_iff.mpr
    (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)⟩
  have h : (∑ i ∈ ({a,b,c} : Finset (Fin n)), ∑ j ∈ ({a,b,c} : Finset (Fin n)),
      val E w i j) = target E x t := congrFun hw t
  have diag (v : Fin n) : val E w v v = 0 := by simp [val]
  simp [ab.ne,ac.ne,bc.ne,diag,target,t] at h
  rw [rev E w b a,rev E w c a,rev E w c b] at h
  split at h
  · rename_i ht
    exact ⟨by linarith, fun hn => by tauto⟩
  · exact ⟨by linarith,fun _ => by linarith⟩

theorem equality_free (no : ¬ HasHit E)
    (minimal : ∀ D : SimpleGraph (Fin n), D < E → HasHit D)
    (eq : E.edgeFinset.card = (E.cliqueFinset 3).card) : E.CliqueFree 4 := by
  intro Q hQ
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by rw [hQ.card_eq]; decide)
  have inj : Function.Injective (triMap E) := by
    intro w v he
    exact sub_eq_zero.mp (kernel_zero E no minimal (w-v) (by rw [map_sub,he,sub_self]))
  have sur : Function.Surjective (triMap E) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp only [Module.finrank_pi,Fintype.card_coe,eq])).mp inj
  obtain ⟨w,hw⟩ := sur (target E x)
  have nw : w ≠ 0 := by
    have h3 : E.IsNClique 3 (Q.erase x) := by
      refine ⟨fun _ ha _ hb ne => hQ.isClique (mem_of_mem_erase ha) (mem_of_mem_erase hb) ne,?_⟩
      rw [card_erase_of_mem hx,hQ.card_eq]
    let t : ↥(E.cliqueFinset 3) := ⟨Q.erase x,mem_cliqueFinset_iff.mpr h3⟩
    have pos : target E x t = 2 := by
      apply if_pos
      intro v hv
      exact hQ.isClique hx (mem_of_mem_erase hv) (Ne.symm (mem_erase.mp hv).1)
    intro z
    rw [← hw,z,map_zero] at pos
    norm_num at pos
  let D : SimpleGraph (Fin n) := {
    Adj := fun a b => E.Adj a b ∧ val E w a b = 0
    symm := ⟨fun a b h => ⟨h.1.symm, (rev E w b a).trans h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have le : D ≤ E := fun _ _ h => h.1
  have lt : D < E := by
    apply lt_of_le_not_ge le
    intro all
    apply nw
    funext e
    obtain ⟨e,he⟩ := e
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : E.Adj a b := (E.mem_edgeSet).mp (mem_edgeFinset.mp he)
      have h := (all hab).2
      rw [val, dif_pos hab] at h
      exact h
  obtain ⟨F,tf,hit⟩ := minimal D lt
  let R : SimpleGraph (Fin n) := {
    Adj := fun a b => E.Adj a b ∧ (val E w a b < 0 ∨ (val E w a b = 0 ∧ F.Adj a b))
    symm := ⟨fun a b h => by
      refine ⟨h.1.symm,?_⟩
      rw [rev E w b a]
      exact h.2.imp id (fun t => ⟨t.1,t.2.symm⟩)⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have nonpos {a b : Fin n} (h : R.Adj a b) : val E w a b ≤ 0 :=
    h.2.elim le_of_lt (fun t => t.1.le)
  have old {a b c : Fin n} (ab : R.Adj a b) (ac : R.Adj a c) (bc : R.Adj b c) : F.Adj a b := by
    have sum := (prescribed E x w hw ab.1 ac.1 bc.1).1
    apply And.right (ab.2.resolve_left ?_)
    intro neg
    linarith only [sum,neg,nonpos ac,nonpos bc]
  apply no
  refine ⟨R,?_,?_⟩
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact tf _ (is3Clique_triple_iff.mpr
      ⟨old ab ac bc,old ac ab bc.symm,old bc ab.symm ac.symm⟩)
  · intro q hq
    by_contra none
    have nonneg {a b : Fin n} (ha : a ∈ q) (hb : b ∈ q) (ab : a ≠ b) : 0 ≤ val E w a b :=
      le_of_not_gt (fun h => none ⟨a,ha,b,hb,hq.1.1 ha hb ab,Or.inl h⟩)
    have cl : D.IsClique (q : Set (Fin n)) := by
      intro a ha b hb ab
      refine ⟨hq.1.1 ha hb ab,?_⟩
      have force {c : Fin n} (hc : c ∈ q) (ac : a ≠ c) (bc : b ≠ c)
          (out : ¬ E.Adj x a ∨ ¬ E.Adj x b ∨ ¬ E.Adj x c) : val E w a b = 0 := by
        have sum := (prescribed E x w hw (hq.1.1 ha hb ab) (hq.1.1 ha hc ac) (hq.1.1 hb hc bc)).2 out
        linarith only [sum,nonneg ha hb ab,nonneg ha hc ac,nonneg hb hc bc]
      obtain ⟨c,hc,ac,bc⟩ := third E no minimal hq ha hb ab
      obtain ⟨v,hv,miss⟩ := escapes_neighbor E x q hq
      by_cases av : a = v
      · exact force hc ac bc (Or.inl (av.symm ▸ miss))
      by_cases bv : b = v
      · exact force hc ac bc (Or.inr (Or.inl (bv.symm ▸ miss)))
      exact force hv av bv (Or.inr (Or.inr miss))
    have hd : D.IsBigMaximalClique q := by
      refine ⟨⟨cl,?_⟩,hq.2⟩
      intro t ht inc
      exact hq.1.2 (fun _ ha _ hb ab => le (ht ha hb ab)) inc
    obtain ⟨a,ha,b,hb,h⟩ := hit q hd
    exact none ⟨a,ha,b,hb,hq.1.1 ha hb h.ne,Or.inr ⟨(cl ha hb h.ne).2,h⟩⟩

end E151Next.Dense
#print axioms E151Next.Dense.equality_free
