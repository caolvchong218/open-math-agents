import WP11Diagonal
namespace WP11
open OMA.S_wp_consistency

/-- A single internal family and one measure-one bad set witness failure.
Every internally small subfamily can be required simultaneously while the
diagonal still fails. -/
def Escapes (E : Membership) (U S κ t : ℕ) : Prop :=
  ∃ f, IsFunction E f t U ∧ ∃ bad, E bad U ∧
    (∀ x, E x bad ↔ E x S ∧ ∃ a B, E a x ∧ GraphValue E f a B ∧ ¬ E x B) ∧
    ∀ F, IsSubset E F U → SmallerThan E F κ →
      ∃ x a B, E x bad ∧ (∀ A, E A F → E x A) ∧ E a x ∧
        GraphValue E f a B ∧ ¬ E x B ∧ ¬ E B F

theorem failure {E : Membership} (Z : ModelsZFC E) {U S κ t : ℕ}
    (ultra : IsCompleteUltrafilter E U S κ) (fail : ¬ IsNormal E U S t) :
    Escapes E U S κ t := by
  classical
  unfold IsNormal at fail
  obtain ⟨f,hf⟩ := not_forall.mp fail
  have fU : IsFunction E f t U := Classical.byContradiction fun hn => hf fun h => (hn h).elim
  obtain ⟨d,hd⟩ := internal Z S f
  have nd : ¬ E d U := fun m => hf (fun _ => ⟨d,m,hd⟩)
  obtain ⟨bad,bu,comp⟩ := (ultra.2.2.2.2.1 d (fun x hx => ((hd x).mp hx).1)).resolve_left nd
  have wrong {x : ℕ} (xs : E x S) (xd : ¬ E x d) :
      ∃ a B, E a x ∧ GraphValue E f a B ∧ ¬ E x B := by
    apply Classical.byContradiction
    intro none
    exact xd ((hd x).mpr ⟨xs,fun a B ax val =>
      Classical.byContradiction (fun out => none ⟨a,B,ax,val,out⟩)⟩)
  refine ⟨f,fU,bad,bu,?_,?_⟩
  · intro x
    rw [comp]
    constructor
    · exact fun h => ⟨h.1,wrong h.1 h.2⟩
    rintro ⟨xs,a,B,ax,val,abs⟩
    exact ⟨xs,fun xd => abs (((hd x).mp xd).2 a B ax val)⟩
  intro F sub sm
  obtain ⟨A,au,ha⟩ := ultra.2.2.2.2.2 F sub sm
  have miss : ¬ IsSubset E A d := fun ad =>
    nd (ultra.2.2.2.1 A d au ad (fun x h => ((hd x).mp h).1))
  obtain ⟨x,hx⟩ := not_forall.mp miss
  have xa : E x A := Classical.byContradiction (fun no => hx (fun u => (no u).elim))
  have xd : ¬ E x d := fun m => hx (fun _ => m)
  obtain ⟨xs,all⟩ := (ha x).mp xa
  obtain ⟨a,B,ax,val,no⟩ := wrong xs xd
  exact ⟨x,a,B,(comp x).mpr ⟨xs,xd⟩,all,ax,val,no,fun m => no (all B m)⟩

/-- At a non-supercompact strong compactness witness there is a single
target cardinal at which all suitable fine ultrafilters admit the obstruction. -/
theorem obstruction {E : Membership} (Z : ModelsZFC E)
    (strong : HasLargeCardinal E false) (no : ¬ HasLargeCardinal E true) :
    ∃ κ ω t, IsCardinal E κ ∧ IsOmega E ω ∧ E ω κ ∧
      IsCardinal E t ∧ (κ=t ∨ E κ t) ∧
      (∃ S U, IsSmallPowerset E S κ t ∧ IsCompleteUltrafilter E U S κ ∧ IsFine E U S t) ∧
      ∀ S U, IsSmallPowerset E S κ t → IsCompleteUltrafilter E U S κ →
        IsFine E U S t → Escapes E U S κ t := by
  classical
  obtain ⟨κ,ω,kc,om,ok,exist⟩ := strong
  have ex : ∃ t, IsCardinal E t ∧ (κ=t ∨ E κ t) ∧
      ¬ ∃ S U, IsSmallPowerset E S κ t ∧ IsCompleteUltrafilter E U S κ ∧
        IsFine E U S t ∧ IsNormal E U S t := by
    apply Classical.byContradiction
    intro none
    apply no
    refine ⟨κ,ω,kc,om,ok,?_⟩
    intro t tc ge
    obtain ⟨S,U,ps,ul,fi,norm⟩ := not_not.mp (fun h => none ⟨t,tc,ge,h⟩)
    exact ⟨S,U,ps,ul,fi,fun _ => norm⟩
  obtain ⟨t,tc,ge,fail⟩ := ex
  obtain ⟨S,U,ps,ul,fi,_⟩ := exist t tc ge
  refine ⟨κ,ω,t,kc,om,ok,tc,ge,⟨S,U,ps,ul,fi⟩,?_⟩
  intro J V small full fine
  exact failure Z full fun n => fail ⟨J,V,small,full,fine,n⟩

end WP11
#print axioms WP11.obstruction
