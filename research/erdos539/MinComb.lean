import Boxes

/-!
Anchored minima give a scale-free splitting lemma at a dimension-dependent
cost. The directed path colors select the two opposite sides of a box.
-/
set_option maxHeartbeats 2200000
namespace MinComb
open Finset AnchorComb
noncomputable section
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def minAt (A : Finset (Vec ι)) (z : Vec ι) := min (count true A z) (count false A z)
def M (A : Finset (Vec ι)) := A.sup (minAt A)
def factor (d : ℕ) : ℕ := 2^(8*(2^d+d+2))
lemma factor_pos (d : ℕ) : 0 < factor d := by unfold factor; positivity
lemma atmono {A B : Finset (Vec ι)} (h : A ⊆ B) (z) :
    minAt A z ≤ minAt B z := min_le_min (cntmono _ h z) (cntmono _ h z)
lemma at_le {A : Finset (Vec ι)} {z} (hz : z ∈ A) : minAt A z ≤ M A := le_sup hz
lemma min_count (s : Bool) (A : Finset (Vec ι)) (z) : minAt A z ≤ count s A z := by
  cases s
  · exact min_le_right _ _
  · exact min_le_left _ _
lemma M_pos {A : Finset (Vec ι)} (h : A.Nonempty) : 0 < M A := by
  obtain ⟨z,hz⟩ := h
  exact (lt_min (cntpos true ⟨z,hz⟩ z) (cntpos false ⟨z,hz⟩ z)).trans_le (at_le hz)

lemma half (F : Finset (Vec ι)) (W : ℕ)
    (hm : ∀ V ⊆ F, F.card ≤ 2*V.card → W ≤ M V) :
    F.card ≤ 2*(F.filter (fun z => W ≤ minAt F z)).card := by
  let p := fun z => W ≤ minAt F z
  let V := F.filter (fun z => ¬ p z)
  have h := card_filter_add_card_filter_not (s:=F) p
  change (F.filter p).card + V.card = F.card at h
  change F.card ≤ 2*(F.filter p).card
  by_contra! bad
  have hv : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hz,he⟩ := exists_mem_eq_sup V hv (minAt V)
  have hl := hm V (filter_subset _ _) (by omega)
  change M V = _ at he
  rw [he] at hl
  exact (mem_filter.mp hz).2 (hl.trans (atmono (filter_subset _ _) z))

lemma decomp (A B : Finset (Vec ι)) (hB : B ⊆ A) (hne : B.Nonempty)
    (i : κ → ι) (j : τ → ι)
    (hij : ∀ x y, proj i x = proj i y → proj j x = proj j y → x = y)
    (P Q : ℕ) (hp : (B.image (proj i)).card ≤ P) (hq : (B.image (proj j)).card ≤ Q) :
    ∃ (U : Finset (Vec κ)) (V : Finset (Vec τ)),
    U.Nonempty ∧ V.Nonempty ∧ U.card ≤ A.card ∧ V.card ≤ A.card ∧
    B.card ≤ 4*Q*U.card ∧ B.card ≤ 4*P*V.card ∧
    M U * M V ≤ M A := by
  let u := proj i
  let v := proj j
  let F := fun a => (fib B u a).image v
  have eqF (a) : (F a).card = (fib B u a).card := by
    apply card_image_of_injOn
    intro x hx y hy he
    exact hij x y ((mfib.mp hx).2.trans (mfib.mp hy).2.symm) he
  have subF (a) : F a ⊆ B.image v := image_subset_image (filter_subset _ _)
  have upper (a) : (F a).card ≤ A.card :=
    ((card_le_card (subF a)).trans card_image_le).trans (card_le_card hB)
  let big := fun a => B.card ≤ 2*P*(fib B u a).card
  let E := B.filter (fun x => big (u x))
  have hE : B.card ≤ 2*E.card :=
    large B u P ((hne.image u).card_pos.trans_le hp) hp
  have hn := hne.card_pos
  have ene : E.Nonempty := card_pos.mp (by omega)
  let choices := (B.image v).powerset.filter (fun V => B.card ≤ 4*P*V.card)
  have choose (a) (ha : big a) (T : Finset (Vec τ)) (ht : T ⊆ F a)
      (hc : (F a).card ≤ 2*T.card) : T ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (ht.trans (subF a)),?_⟩
    calc
      B.card ≤ 2*P*(F a).card := by rw [eqF]; exact ha
      _ ≤ 2*P*(2*T.card) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring
  have cn : choices.Nonempty := by
    obtain ⟨x,hx⟩ := ene
    exact ⟨_,choose _ (mem_filter.mp hx).2 _ Subset.rfl (by omega)⟩
  obtain ⟨V,hV,hmin⟩ := exists_min_image choices M cn
  obtain ⟨hvsub,hvcard⟩ := mem_filter.mp hV
  have hvne : V.Nonempty := by
    by_contra h; simp [not_nonempty_iff_eq_empty.mp h] at hvcard
    exact hne.ne_empty hvcard
  let H := E.filter (fun x => M V ≤ minAt (F (u x)) (v x))
  have hHB : H ⊆ B := (filter_subset _ _).trans (filter_subset _ _)
  have hH : E.card ≤ 2 * H.card := by
    let T := E.image u
    rw [sumfib E u T (fun _ hx => mem_image_of_mem _ hx),
      sumfib H u T (fun _ hx => mem_image_of_mem _ (mem_filter.mp hx).1), mul_sum]
    apply sum_le_sum
    intro a ha
    obtain ⟨x,hx,hxa⟩ := mem_image.mp ha
    have ba : big a := hxa ▸ (mem_filter.mp hx).2
    have sub : fib E u a ⊆ fib B u a := by
      intro y hy; exact mfib.mpr ⟨(mem_filter.mp (mfib.mp hy).1).1,(mfib.mp hy).2⟩
    let G := (F a).filter (fun z => M V ≤ minAt (F a) z)
    have hg : (F a).card ≤ 2*G.card :=
      half _ _ (fun W hw hc => hmin W (choose a ba W hw hc))
    have sub' : G ⊆ (fib H u a).image v := by
      intro w hw
      obtain ⟨hw,hr⟩ := mem_filter.mp hw
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
      obtain ⟨hy,he⟩ := mfib.mp hy
      exact mem_image_of_mem _ (mfib.mpr ⟨mem_filter.mpr
        ⟨mem_filter.mpr ⟨hy,he.symm ▸ ba⟩,he.symm ▸ hr⟩,he⟩)
    rw [eqF] at hg
    exact ((card_le_card sub).trans hg).trans
      (Nat.mul_le_mul_left 2 ((card_le_card sub').trans card_image_le))
  obtain ⟨w,hw,hc⟩ := bucket H v (B.image v) (fun _ hx => mem_image_of_mem _ (hHB hx)) (hne.image v)
  let X := fib H v w
  have hX : B.card ≤ 4*Q*X.card := by
    have h₁ : B.card ≤ 4*H.card := by omega
    calc
      _ ≤ 4*H.card := h₁
      _ ≤ 4*(Q*X.card) := Nat.mul_le_mul_left 4 (hc.trans (Nat.mul_le_mul_right _ hq))
      _ = _ := by ring
  let U := X.image u
  have data {x} (hx : x ∈ X) : x ∈ B ∧ v x = w ∧ M V ≤ minAt (F (u x)) w := by
    obtain ⟨hx,hv⟩ := mfib.mp hx
    exact ⟨hHB hx,hv,hv ▸ (mem_filter.mp hx).2⟩
  have eqU : U.card = X.card := card_image_of_injOn (by
    intro x hx y hy he
    exact hij x y he ((data hx).2.1.trans (data hy).2.1.symm))
  rw [← eqU] at hX
  have une : U.Nonempty := by
    by_contra h; simp [not_nonempty_iff_eq_empty.mp h] at hX
    exact hne.ne_empty hX
  refine ⟨U,V,une,hvne,?_,?_,hX,hvcard,?_⟩
  · rw [eqU]; exact card_le_card (fun _ hx => hB (data hx).1)
  · exact ((card_le_card (mem_powerset.mp hvsub)).trans card_image_le).trans (card_le_card hB)
  obtain ⟨a,ha,haeq⟩ := exists_mem_eq_sup U une (minAt U)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  change M U = minAt U (proj i z) at haeq
  have hzv : proj j z = w := (data hz).2.1
  have bound (s : Bool) : M U * M V ≤ count s A z := by
    rw [haeq]
    refine (Nat.mul_le_mul_right _ (min_count s _ _)).trans (amplify A B hB i j U s z (M V) ?_)
    intro c hc'
    rw [hzv]
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc'
    exact (data hx).2.2.trans (min_count _ _ _)
  exact (le_min (bound true) (bound false)).trans (at_le (hB (data hz).1))

lemma const_le (d : ℕ) : 2*((2^(2^d))^4*(2^d)^2)*4 ≤ factor d := by
  unfold factor
  calc
    _ = 2^(2^d*4+d*2+3) := by simp only [pow_add,pow_mul]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem split (A : Finset (ι → ℝ)) (h : A.Nonempty) :
    A.card ≤ factor (Fintype.card ι) * M A ∨
    ∃ (κ τ : Type) (_ : Fintype κ) (_ : Fintype τ)
      (U : Finset (κ → ℝ)) (V : Finset (τ → ℝ)),
      0 < Fintype.card κ ∧ 0 < Fintype.card τ ∧
      Fintype.card ι = Fintype.card κ + Fintype.card τ ∧
      U.Nonempty ∧ V.Nonempty ∧
      A.card ≤ factor (Fintype.card ι)*M A*U.card ∧
      A.card ≤ factor (Fintype.card ι)*M A*V.card ∧ M U * M V ≤ M A := by
  classical
  obtain ⟨s,E,he,hs,hs'⟩ : ∃ (s : Bool) (E : Finset (Vec ι)), E ⊆ A ∧
      A.card ≤ 2*E.card ∧ ∀ z ∈ E, count s A z ≤ M A := by
    let p := fun z => count true A z ≤ count false A z
    have hc := card_filter_add_card_filter_not (s:=A) p
    let F := A.filter (fun z => ¬p z)
    change (A.filter p).card + F.card = A.card at hc
    by_cases h₁ : A.card ≤ 2*(A.filter p).card
    · refine ⟨true,_,filter_subset _ _,h₁,?_⟩
      intro z hz
      have hh := at_le (mem_filter.mp hz).1
      rw [minAt,min_eq_left (mem_filter.mp hz).2] at hh
      exact hh
    · refine ⟨false,F,filter_subset _ _,by omega,?_⟩
      intro z hz
      have hh := at_le (mem_filter.mp hz).1
      rw [minAt,min_eq_right (le_of_not_ge (mem_filter.mp hz).2)] at hh
      exact hh
  have hn := h.card_pos
  let col := fun (x y : Vec ι) => univ.filter (fun l => good s (x l) (y l))
  obtain ⟨x,hx,y,hy,S,B,hBE,hbound,hprop⟩ :=
    Boxes.paths E (card_pos.mp (by omega)) col
  have hBA := hBE.trans he
  let d := Fintype.card ι
  let c := 2*((2^(2^d))^4*(2^d)^2)
  have hc : A.card ≤ c*B.card := by
    simp only [Fintype.card_finset] at hbound
    exact hs.trans ((Nat.mul_le_mul_left _ hbound).trans_eq (by unfold c d; ring))
  have cf : c*4 ≤ factor d := const_le d
  have hbn : B.Nonempty := by
    by_contra h'; simp [not_nonempty_iff_eq_empty.mp h'] at hc
    exact h.ne_empty hc
  have hplus (w) (hw : w ∈ B) (l) (hl : l ∈ S) : good s (x l) (w l) := by
    simpa [← (hprop w hw).1,col] using hl
  have hminus (w) (hw : w ∈ B) (l) (hl : l ∈ Sᶜ) : good s (y l) (w l) := by
    have hh : ¬ good s (w l) (y l) := by simpa [← (hprop w hw).2,col] using hl
    cases s <;> simp [good] at hh ⊢ <;> linarith
  have easy (z) (hz : z ∈ E) (hz' : ∀ w ∈ B, ∀ l, good s (z l) (w l)) :
      A.card ≤ factor d * M A := by
    have hh := projcap s id B A hBA z hz'
    have heq : proj (id : ι → ι) = id := rfl
    simp only [heq,image_id] at hh
    exact hc.trans (Nat.mul_le_mul (by omega) (hh.trans (hs' z hz)))
  by_cases hem : S = ∅
  · exact Or.inl (easy y hy (fun w hw l => hminus w hw l (by simp [hem])))
  by_cases hem' : Sᶜ = ∅
  · left
    apply easy x hx
    intro w hw l
    apply hplus w hw l
    by_contra hl
    have hh : l ∈ Sᶜ := mem_compl.mpr hl
    simp [hem'] at hh
  right
  let i : ↥S → ι := Subtype.val
  let j : ↥(Sᶜ) → ι := Subtype.val
  have hij : ∀ x y, proj i x = proj i y → proj j x = proj j y → x = y := by
    intro x y h₁ h₂
    funext l
    by_cases hl : l ∈ S
    · exact congrFun h₁ ⟨l,hl⟩
    · exact congrFun h₂ ⟨l,mem_compl.mpr hl⟩
  have h₁ := projcap s i B A hBA x (fun w hw l => hplus w hw _ l.property)
  have h₂ := projcap s j B A hBA y (fun w hw l => hminus w hw _ l.property)
  obtain ⟨U,V,hu,hv,_,_,hub,hvb,hr⟩ :=
    decomp A B hBA hbn i j hij (M A) (M A) (h₁.trans (hs' x hx)) (h₂.trans (hs' y hy))
  have conv (t : ℕ) (ht : B.card ≤ 4*M A*t) : A.card ≤ factor d*M A*t := calc
    _ ≤ c*(4*M A*t) := hc.trans (Nat.mul_le_mul_left _ ht)
    _ = (c*4)*M A*t := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cf)
  refine ⟨↥S,↥(Sᶜ),inferInstance,inferInstance,U,V,?_,?_,?_,hu,hv,conv _ hub,conv _ hvb,hr⟩
  · simpa only [Fintype.card_coe] using (nonempty_iff_ne_empty.mpr hem).card_pos
  · simpa only [Fintype.card_coe] using (nonempty_iff_ne_empty.mpr hem').card_pos
  · simp only [Fintype.card_coe]
    rw [card_compl]
    have := card_le_univ S
    omega
end
end MinComb
#print axioms MinComb.split
