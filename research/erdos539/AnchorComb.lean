import Mathlib

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
/-!
Anchor products and dyadic fiber decomposition for the positive orthant.
All bounds below avoid real powers. The only logarithm is the integer
logarithm used to bucket sizes of sets of positive labels.
-/

namespace AnchorComb
noncomputable section
open Finset
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
abbrev Vec (ι : Type) := ι → ℝ

def part (x y : Vec ι) : Vec ι := fun i => max (x i - y i) 0
def lab (s : Bool) (z x : Vec ι) := if s then part x z else part z x
def count (s : Bool) (A : Finset (Vec ι)) (z : Vec ι) := (A.image (lab s z)).card
def prodAt (A : Finset (Vec ι)) (z : Vec ι) := count true A z * count false A z
def R2 (A : Finset (Vec ι)) := A.sup (prodAt A)

lemma cntpos (s : Bool) {A : Finset (Vec ι)} (h : A.Nonempty) (z) :
    0 < count s A z := (h.image _).card_pos
lemma cntmono (s : Bool) {A B : Finset (Vec ι)} (h : A ⊆ B) (z) :
    count s A z ≤ count s B z := card_le_card (image_subset_image h)
lemma atmono {A B : Finset (Vec ι)} (h : A ⊆ B) (z) :
    prodAt A z ≤ prodAt B z := Nat.mul_le_mul (cntmono _ h z) (cntmono _ h z)
lemma at_le {A : Finset (Vec ι)} {z} (hz : z ∈ A) : prodAt A z ≤ R2 A := le_sup hz

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
def fib (B : Finset X) (u : X → Y) (a : Y) := B.filter (fun x => u x = a)
@[simp] lemma mfib {B : Finset X} {u : X → Y} {a x} :
    x ∈ fib B u a ↔ x ∈ B ∧ u x = a := mem_filter
lemma sumfib (B : Finset X) (u : X → Y) (T : Finset Y) (h : ∀ x ∈ B, u x ∈ T) :
    B.card = ∑ a ∈ T, (fib B u a).card := card_eq_sum_card_fiberwise h
lemma bucket (B : Finset X) (u : X → Y) (T : Finset Y)
    (h : ∀ x ∈ B, u x ∈ T) (hne : T.Nonempty) :
    ∃ a ∈ T, B.card ≤ T.card * (fib B u a).card := by
  obtain ⟨a,ha,hmax⟩ := exists_max_image T (fun b => (fib B u b).card) hne
  refine ⟨a,ha,?_⟩
  rw [sumfib B u T h]
  simpa using sum_le_sum hmax

lemma large (B : Finset X) (u : X → Y) (P : ℕ) (_hp : 0 < P)
    (hc : (B.image u).card ≤ P) :
    B.card ≤ 2 * (B.filter (fun x => B.card ≤ 2*P*(fib B u (u x)).card)).card := by
  let p := fun x => B.card ≤ 2*P*(fib B u (u x)).card
  let E := B.filter (fun x => ¬ p x)
  have he : 2 * E.card ≤ B.card := by
    by_cases hn : E.Nonempty
    · obtain ⟨a,ha,hb⟩ := bucket E u (E.image u) (fun _ hx => mem_image_of_mem _ hx) (hn.image u)
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      have hl := (mem_filter.mp hx).2
      change ¬B.card ≤ 2*P*(fib B u (u x)).card at hl
      have hEB : E ⊆ B := filter_subset _ _
      have hc' := (card_le_card (image_subset_image (f:=u) hEB)).trans hc
      have hF : fib E u (u x) ⊆ fib B u (u x) := by
        intro y hy
        exact mfib.mpr ⟨hEB (mfib.mp hy).1,(mfib.mp hy).2⟩
      have hh := hb.trans (Nat.mul_le_mul hc' (card_le_card hF))
      rw [mul_assoc] at hl
      omega
    · simp [not_nonempty_iff_eq_empty.mp hn]
  have hh := card_filter_add_card_filter_not (s:=B) p
  change (B.filter p).card + E.card = B.card at hh
  change B.card ≤ 2 * (B.filter p).card
  omega

lemma half (F : Finset (Vec ι)) (M : ℕ)
    (hm : ∀ V ⊆ F, F.card ≤ 2*V.card → M ≤ R2 V) :
    F.card ≤ 2*(F.filter (fun z => M ≤ prodAt F z)).card := by
  let p := fun z => M ≤ prodAt F z
  let V := F.filter (fun z => ¬ p z)
  have h := card_filter_add_card_filter_not (s:=F) p
  change (F.filter p).card + V.card = F.card at h
  change F.card ≤ 2*(F.filter p).card
  by_contra! bad
  have hv : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hz,he⟩ := exists_mem_eq_sup V hv (prodAt V)
  have hl := hm V (filter_subset _ _) (by omega)
  change R2 V = _ at he
  rw [he] at hl
  exact (mem_filter.mp hz).2 (hl.trans (atmono (filter_subset _ _) z))

def proj (i : κ → ι) (x : Vec ι) : Vec κ := x ∘ i
lemma map_lab (i : κ → ι) (s) (z x : Vec ι) :
    proj i (lab s z x) = lab s (proj i z) (proj i x) := by cases s <;> rfl

lemma amplify (A B : Finset (Vec ι)) (hB : B ⊆ A)
    (i : κ → ι) (j : τ → ι) (U : Finset (Vec κ)) (s : Bool) (z : Vec ι) (t : ℕ)
    (h : ∀ a ∈ U, t ≤ count s ((fib B (proj i) a).image (proj j)) (proj j z)) :
    count s U (proj i z) * t ≤ count s A z := by
  let L := A.image (lab s z)
  let H := U.image (lab s (proj i z))
  have hmin : ∀ b ∈ H, t ≤ (fib L (proj i) b).card := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    refine (h a ha).trans ((card_le_card ?_).trans (card_image_le (f:=proj j)))
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨lab s z x, mfib.mpr ⟨mem_image_of_mem _ (hB (mfib.mp hx).1),?_⟩,
      map_lab j s z x⟩
    rw [map_lab, (mfib.mp hx).2]
  change H.card*t ≤ L.card
  calc
    _ = ∑ _ ∈ H, t := by simp
    _ ≤ ∑ b ∈ H, (fib L (proj i) b).card := sum_le_sum hmin
    _ ≤ ∑ b ∈ H ∪ L.image (proj i), (fib L (proj i) b).card :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; omega)
    _ = _ := (sumfib _ _ _ (fun _ hx => mem_union_right _ (mem_image_of_mem _ hx))).symm

/-- Use one common lower bound for all large fiber products by minimizing
over sufficiently large subsets of the whole second projection. -/
lemma decomp (A B : Finset (Vec ι)) (hB : B ⊆ A) (hne : B.Nonempty)
    (i : κ → ι) (j : τ → ι)
    (hij : ∀ x y, proj i x = proj i y → proj j x = proj j y → x = y)
    (P Q : ℕ) (hp : (B.image (proj i)).card ≤ P) (hq : (B.image (proj j)).card ≤ Q) :
    ∃ (U : Finset (Vec κ)) (V : Finset (Vec τ)),
    U.Nonempty ∧ V.Nonempty ∧ U.card ≤ A.card ∧ V.card ≤ A.card ∧
    B.card ≤ 4*Q*(1+Nat.log 2 A.card)*U.card ∧ B.card ≤ 4*P*V.card ∧
    R2 U * R2 V ≤ 2 * R2 A := by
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
  obtain ⟨V,hV,hmin⟩ := exists_min_image choices R2 cn
  obtain ⟨hvsub,hvcard⟩ := mem_filter.mp hV
  have hvne : V.Nonempty := by
    by_contra h; simp [not_nonempty_iff_eq_empty.mp h] at hvcard
    exact hne.ne_empty hvcard
  let H := E.filter (fun x => R2 V ≤ prodAt (F (u x)) (v x))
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
    let G := (F a).filter (fun z => R2 V ≤ prodAt (F a) z)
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
  let key := fun x => Nat.log 2 (count true (F (u x)) w)
  let L := 1+Nat.log 2 A.card
  have valid : ∀ x ∈ X, key x ∈ range L := by
    intro x _
    have hc' : count true (F (u x)) w ≤ A.card := card_image_le.trans (upper _)
    have lt := Nat.log_mono_right (b:=2) hc'
    exact mem_range.mpr (by dsimp [key,L]; omega)
  obtain ⟨r,hr,hrc⟩ := bucket X key (range L) valid ⟨0,mem_range.mpr (by dsimp [L]; omega)⟩
  let Y := fib X key r
  let U := Y.image u
  have data {x} (hx : x ∈ Y) : x ∈ B ∧ v x = w ∧ key x = r ∧ R2 V ≤ prodAt (F (u x)) w := by
    obtain ⟨hx,he⟩ := mfib.mp hx
    obtain ⟨hx,hv⟩ := mfib.mp hx
    exact ⟨hHB hx,hv,he,hv ▸ (mem_filter.mp hx).2⟩
  have eqU : U.card = Y.card := card_image_of_injOn (by
    intro x hx y hy he
    exact hij x y he ((data hx).2.1.trans (data hy).2.1.symm))
  have hU : B.card ≤ 4*Q*L*U.card := by
    rw [eqU, mul_assoc]
    exact hX.trans (Nat.mul_le_mul_left _ (by simpa only [card_range] using hrc))
  have une : U.Nonempty := by
    by_contra h; simp [not_nonempty_iff_eq_empty.mp h] at hU
    exact hne.ne_empty hU
  refine ⟨U,V,une,hvne,?_,?_,hU,hvcard,?_⟩
  · rw [eqU]; exact card_le_card (fun _ hx => hB (data hx).1)
  · exact ((card_le_card (mem_powerset.mp hvsub)).trans card_image_le).trans (card_le_card hB)
  obtain ⟨a,ha,haeq⟩ := exists_mem_eq_sup U une (prodAt U)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  obtain ⟨b,hb,hbm⟩ := exists_min_image U (fun b => count false (F b) w) une
  have bounds (c) (hc' : c ∈ U) :
      2^r ≤ count true (F c) w ∧ count true (F c) w ≤ 2*2^r ∧ R2 V ≤ prodAt (F c) w := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc'
    obtain ⟨hxB,_,he,hh⟩ := data hx
    have hpos := cntpos true (show (F (u x)).Nonempty from
      ⟨v x,mem_image_of_mem _ (mfib.mpr ⟨hxB,rfl⟩)⟩) w
    change Nat.log 2 _ = r at he
    have lo := Nat.pow_log_le_self 2 hpos.ne'
    have hi := Nat.lt_pow_succ_log_self (b:=2) (by decide) (count true (F (u x)) w)
    rw [he] at lo hi
    rw [pow_succ, mul_comm] at hi
    exact ⟨lo,hi.le,hh⟩
  let t := count false (F b) w
  have lower : R2 V ≤ (2*2^r)*t :=
    (bounds b hb).2.2.trans (Nat.mul_le_mul_right _ (bounds b hb).2.1)
  have hzv : proj j z = w := (data hz).2.1
  have plus := amplify A B hB i j U true z (2^r) (by
    intro c hc'; rw [hzv]; exact (bounds c hc').1)
  have minus := amplify A B hB i j U false z t (by
    intro c hc'; rw [hzv]; exact hbm c hc')
  change R2 U = prodAt U (proj i z) at haeq
  rw [haeq]
  calc
    _ ≤ prodAt U (proj i z) * ((2*2^r)*t) := Nat.mul_le_mul_left _ lower
    _ = 2*((count true U (proj i z)*2^r)*(count false U (proj i z)*t)) := by unfold prodAt; ring
    _ ≤ 2*prodAt A z := Nat.mul_le_mul_left _ (Nat.mul_le_mul plus minus)
    _ ≤ 2*R2 A := Nat.mul_le_mul_left _ (at_le (hB (data hz).1))

def good (s : Bool) (a b : ℝ) : Prop := if s then a ≤ b else b ≤ a
lemma good_rev (s : Bool) (a b : ℝ) : good (!s) b a ↔ good s a b := by cases s <;> rfl
lemma projcap (s : Bool) (i : κ → ι) (B A : Finset (Vec ι)) (hBA : B ⊆ A)
    (z : Vec ι) (h : ∀ x ∈ B, ∀ l, good s (z (i l)) (x (i l))) :
    (B.image (proj i)).card ≤ count s A z := by
  let decode := fun (y : Vec ι) (l : κ) =>
    if s then z (i l) + y (i l) else z (i l) - y (i l)
  have sub : B.image (proj i) ⊆ (A.image (lab s z)).image decode := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨lab s z x,mem_image_of_mem _ (hBA hx),?_⟩
    funext l
    have hl := h x hx l
    cases s <;> simp [good] at hl <;> simp [decode,lab,part,proj,max_eq_left (sub_nonneg.mpr hl)]
  exact (card_le_card sub).trans card_image_le

/-- Swap the whole dense class of directed pairs if necessary, so that the
smaller block uses the specified orientation. -/
lemma pattern [DecidableEq ι] (s : Bool) (A : Finset (Vec ι)) (hn : A.Nonempty) :
    ∃ (S : Finset ι) (z : Vec ι) (B : Finset (Vec ι)),
      S.card ≤ Sᶜ.card ∧ z ∈ A ∧ B ⊆ A ∧ A.card ≤ 2^(Fintype.card ι)*B.card ∧
      (∀ x ∈ B, ∀ l ∈ S, good s (z l) (x l)) ∧
      (∀ x ∈ B, ∀ l ∈ Sᶜ, good (!s) (z l) (x l)) := by
  classical
  let pat := fun (p : Vec ι × Vec ι) => univ.filter (fun l => good s (p.1 l) (p.2 l))
  obtain ⟨S,_,hc⟩ := bucket (A ×ˢ A) pat univ (fun _ _ => mem_univ _) univ_nonempty
  let X := fib (A ×ˢ A) pat S
  have hx : A.card*A.card ≤ 2^(Fintype.card ι)*X.card := by simpa [X] using hc
  have data (p) (hp : p ∈ X) : p.1 ∈ A ∧ p.2 ∈ A ∧
      (∀ l ∈ S, good s (p.1 l) (p.2 l)) ∧
      (∀ l ∈ Sᶜ, good (!s) (p.1 l) (p.2 l)) := by
    obtain ⟨ha,he⟩ := mfib.mp hp
    refine ⟨(mem_product.mp ha).1,(mem_product.mp ha).2,?_,?_⟩
    · intro l hl
      simpa [← he,pat] using hl
    · intro l hl
      have hg : ¬good s (p.1 l) (p.2 l) := by simpa [← he,pat] using hl
      cases s <;> simp [good] at hg ⊢ <;> linarith
  obtain ⟨T,Y,ht,hy,hdata⟩ : ∃ (T : Finset ι) (Y : Finset (Vec ι × Vec ι)),
      T.card ≤ Tᶜ.card ∧ X.card = Y.card ∧ ∀ p ∈ Y, p.1 ∈ A ∧ p.2 ∈ A ∧
      (∀ l ∈ T, good s (p.1 l) (p.2 l)) ∧
      (∀ l ∈ Tᶜ, good (!s) (p.1 l) (p.2 l)) := by
    by_cases hd : S.card ≤ Sᶜ.card
    · exact ⟨S,X,hd,rfl,data⟩
    · refine ⟨Sᶜ,X.image Prod.swap,by simpa using le_of_not_ge hd,?_,?_⟩
      · symm
        apply card_image_of_injective
        intro x y he
        simpa using congrArg Prod.swap he
      intro t h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨h₁,h₂,h₃,h₄⟩ := data p hp
      refine ⟨h₂,h₁,?_,?_⟩
      · intro l hl
        exact (good_rev s _ _).mp (h₄ l hl)
      · intro l hl
        exact (good_rev s _ _).mpr (h₃ l (by simpa using hl))
  obtain ⟨z,hz,hb⟩ := bucket Y Prod.fst A (fun p hp => (hdata p hp).1) hn
  let B := (fib Y Prod.fst z).image Prod.snd
  have heq : B.card = (fib Y Prod.fst z).card := card_image_of_injOn (by
    intro x hx' y hy' h
    exact Prod.ext ((mfib.mp hx').2.trans (mfib.mp hy').2.symm) h)
  have memb {x} (h : x ∈ B) : (z,x) ∈ Y := by
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hp,he⟩ := mfib.mp hp
    simpa only [← he] using hp
  refine ⟨T,z,B,ht,hz,(fun _ h => (hdata _ (memb h)).2.1),?_,
    (fun _ h => (hdata _ (memb h)).2.2.1),(fun _ h => (hdata _ (memb h)).2.2.2)⟩
  rw [hy] at hx
  rw [← heq] at hb
  apply Nat.le_of_mul_le_mul_left _ hn.card_pos
  exact hx.trans ((Nat.mul_le_mul_left _ hb).trans_eq (by ring))

theorem split (A : Finset (ι → ℝ)) (h : A.Nonempty) :
    A.card^2 ≤ (2^(Fintype.card ι+1))^2 * R2 A ∨
    ∃ (κ τ : Type) (_ : Fintype κ) (_ : Fintype τ) (P Q : ℕ)
      (U : Finset (κ → ℝ)) (V : Finset (τ → ℝ)),
      0 < Fintype.card κ ∧ Fintype.card κ ≤ Fintype.card τ ∧
      Fintype.card ι = Fintype.card κ + Fintype.card τ ∧
      0 < Q ∧ Q ≤ P ∧ P*Q ≤ R2 A ∧ U.Nonempty ∧ V.Nonempty ∧
      U.card ≤ A.card ∧ V.card ≤ A.card ∧
      A.card ≤ 2^(Fintype.card ι+3)*Q*(1+Nat.log 2 A.card)*U.card ∧
      A.card ≤ 2^(Fintype.card ι+3)*P*V.card ∧ R2 U * R2 V ≤ 2*R2 A := by
  classical
  obtain ⟨s,E,he,hs,hs'⟩ : ∃ (s : Bool) (E : Finset (Vec ι)), E ⊆ A ∧
      A.card ≤ 2*E.card ∧ ∀ z ∈ E, count (!s) A z ≤ count s A z := by
    let p := fun z => count false A z ≤ count true A z
    have hc := card_filter_add_card_filter_not (s:=A) p
    let F := A.filter (fun z => ¬p z)
    change (A.filter p).card + F.card = A.card at hc
    by_cases h₁ : A.card ≤ 2*(A.filter p).card
    · exact ⟨true,_,filter_subset _ _,h₁,fun _ hz => (mem_filter.mp hz).2⟩
    · exact ⟨false,F,filter_subset _ _,by omega,
        fun _ hz => le_of_not_ge (mem_filter.mp hz).2⟩
  have hn := h.card_pos
  obtain ⟨S,z,B,hd,hz,hBE,hcard,hplus,hminus⟩ :=
    pattern s E (card_pos.mp (by omega))
  have hBA := hBE.trans he
  let P := count s A z
  let Q := count (!s) A z
  have hq : 0 < Q := cntpos _ h z
  have hp : Q ≤ P := hs' z hz
  have hpq : P*Q ≤ R2 A := by
    have ht := at_le (he hz)
    cases s <;> simpa [P,Q,prodAt,mul_comm] using ht
  have hc : A.card ≤ 2^(Fintype.card ι+1)*B.card := by
    exact hs.trans ((Nat.mul_le_mul_left _ hcard).trans_eq (by rw [pow_succ]; ring))
  have hbn : B.Nonempty := by
    by_contra h'; simp [not_nonempty_iff_eq_empty.mp h'] at hc
    exact h.ne_empty hc
  by_cases hem : S = ∅
  · left
    have hh : B.card ≤ Q := by
      have ht := projcap (!s) id B A hBA z (fun x hx l => hminus x hx l (by simp [hem]))
      have heq : proj (id : ι → ι) = id := rfl
      simpa [heq,Q] using ht
    have hnc := hc.trans (Nat.mul_le_mul_left _ hh)
    calc
      _ ≤ (2^(Fintype.card ι+1)*Q)^2 := Nat.pow_le_pow_left hnc _
      _ ≤ _ := by rw [mul_pow, pow_two Q]; exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hp).trans hpq)
  right
  let i : ↥S → ι := Subtype.val
  let j : ↥(Sᶜ) → ι := Subtype.val
  have hij : ∀ x y, proj i x = proj i y → proj j x = proj j y → x = y := by
    intro x y h₁ h₂
    funext l
    by_cases hl : l ∈ S
    · exact congrFun h₁ ⟨l,hl⟩
    · exact congrFun h₂ ⟨l,mem_compl.mpr hl⟩
  have h₁ := projcap s i B A hBA z (fun x hx l => hplus x hx _ l.property)
  have h₂ := projcap (!s) j B A hBA z (fun x hx l => hminus x hx _ l.property)
  obtain ⟨U,V,hu,hv,hua,hva,hub,hvb,hr⟩ := decomp A B hBA hbn i j hij P Q h₁ h₂
  refine ⟨↥S,↥(Sᶜ),inferInstance,inferInstance,P,Q,U,V,?_,?_,?_,hq,hp,hpq,hu,hv,hua,hva,?_,?_,hr⟩
  · simpa using (nonempty_iff_ne_empty.mpr hem).card_pos
  · simpa only [Fintype.card_coe] using hd
  · simp only [Fintype.card_coe]
    rw [card_compl]
    have := card_le_univ S
    omega
  · exact hc.trans ((Nat.mul_le_mul_left _ hub).trans_eq (by simp only [pow_add]; ring))
  · exact hc.trans ((Nat.mul_le_mul_left _ hvb).trans_eq (by simp only [pow_add]; ring))
end
end AnchorComb
#print axioms AnchorComb.split

