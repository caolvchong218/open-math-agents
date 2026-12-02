import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Duplicating adjacent square-root-density Sidon rulers refutes the
universal sparse-overlap condition. The rulers use the classical
Erdős–Turán quadratic construction. -/
namespace Rulers
open Finset

def mark (p x : ℕ) := (2*p)*x + x^2 % p

lemma mark_lt {p x : ℕ} (hx : x < p) : mark p x < 2*p^2 := by
  have h := Nat.mod_lt (x^2) (show 0 < p by omega)
  have hh := Nat.mul_le_mul_left (2*p) (show x+1 ≤ p by omega)
  unfold mark
  nlinarith only [h,hh]

lemma digits {p x y z w : ℕ} (hp : 0 < p)
    (h : mark p x + mark p y = mark p z + mark p w) :
    x+y = z+w ∧ x^2 % p + y^2 % p = z^2 % p + w^2 % p := by
  have eq : (2*p)*(x+y)+(x^2 % p + y^2 % p) =
      (2*p)*(z+w)+(z^2 % p + w^2 % p) := by
    simpa only [mark,mul_add,add_add_add_comm] using h
  have small (a b : ℕ) : a^2 % p + b^2 % p < 2*p := by
    have := Nat.mod_lt (a^2) hp
    have := Nat.mod_lt (b^2) hp
    omega
  have hl := congrArg (fun n : ℕ => n % (2*p)) eq
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (small x y), Nat.mod_eq_of_lt (small z w)] at hl
  refine ⟨?_,hl⟩
  rw [hl] at eq
  exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel eq)

lemma mark_inj {p : ℕ} (hp : 0 < p) : Function.Injective (mark p) := by
  intro x y h
  have he := (digits hp (congrArg (fun n => n + mark p 0) h)).1
  omega

lemma same_pair {p x y z w : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hx : x < p) (hz : z < p) (hw : w < p)
    (h : mark p x + mark p y = mark p z + mark p w) :
    (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨h₁,h₂⟩ := digits hp.pos h
  have cast_inj {a b : ℕ} (ha : a < p) (hb : b < p)
      (he : (a : ZMod p) = b) : a=b := by
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using congrArg ZMod.val he
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro he
    have := cast_inj hodd hp.pos (by simpa using he)
    omega
  have hs : (x:ZMod p)+y = (z:ZMod p)+w := by
    simpa using congrArg (fun n : ℕ => (n:ZMod p)) h₁
  have hsq : (x:ZMod p)^2+(y:ZMod p)^2 = (z:ZMod p)^2+(w:ZMod p)^2 := by
    simpa using congrArg (fun n : ℕ => (n:ZMod p)) h₂
  have he : (2:ZMod p) * (((x:ZMod p)-z)*((x:ZMod p)-w)) = 0 := by
    linear_combination hsq + ((x:ZMod p)-y-z-w) * hs
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left htwo) with e|e
  · have := cast_inj hx hz (sub_eq_zero.mp e)
    exact Or.inl ⟨this,by omega⟩
  · have := cast_inj hx hw (sub_eq_zero.mp e)
    exact Or.inr ⟨this,by omega⟩

def ruler (a p : ℕ) := (range p).image (fun x => a+mark p x)
lemma ruler_card (a p : ℕ) (hp : 0 < p) : (ruler a p).card = p := by
  have h : Function.Injective (fun x => a+mark p x) := fun _ _ he =>
    mark_inj hp (Nat.add_left_cancel he)
  rw [ruler,card_image_of_injective _ h,card_range]

lemma ruler_sidon (a p : ℕ) (hp : p.Prime) (hodd : 2 < p) :
    IsSidon (ruler a p : Set ℕ) := by
  intro X hX Z hZ Y hY W hW he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hZ
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hW
  have he' : mark p x + mark p y = mark p z + mark p w := by omega
  rcases same_pair hp hodd (mem_range.mp hx) (mem_range.mp hz) (mem_range.mp hw) he'
    with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
theorem block {j : ℕ} (hj : 6 ≤ j) :
    ∃ B : Finset ℕ, B ⊆ Ico (2^j) (2^(j+1)) ∧ IsSidon (B : Set ℕ) ∧
       2^j ≤ 32*B.card^2 := by
  let k := j/2-2
  let t := 2^k
  have ht : 2 ≤ t := by
    simpa [t] using Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ k by dsimp [k]; omega)
  obtain ⟨p,hp,hpt,hpt'⟩ := Nat.bertrand t (by omega)
  have lo : 16*t^2 ≤ 2^j := calc
    _ = 2^(4+k*2) := by unfold t; rw [pow_add,pow_mul]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
  have hi : 2^j ≤ 32*t^2 := calc
    _ ≤ 2^(5+k*2) := Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
    _ = _ := by unfold t; rw [pow_add,pow_mul]; norm_num
  have limit : 2*p^2 ≤ 2^j := by
    have h := Nat.pow_le_pow_left hpt' 2
    nlinarith only [lo,h]
  refine ⟨ruler (2^j) p,?_,ruler_sidon _ _ hp (by omega),?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have hl := (mark_lt (mem_range.mp hy)).trans_le limit
    rw [mem_Ico,pow_succ]
    omega
  · rw [ruler_card _ _ hp.pos]
    exact hi.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpt.le 2))

end Rulers

namespace RulerObstruction
open Finset

lemma sidon_shift (S : Finset ℕ) (hS : IsSidon (S : Set ℕ)) (t : ℕ) :
    IsSidon (S.image (fun x => x+t) : Set ℕ) := by
  intro X hX Z hZ Y hY W hW he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hZ
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hW
  have hh : x+y=z+w := by omega
  rcases hS x hx z hz y hy w hw hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

/-- Each odd block repeats the preceding even block, preserving all differences. -/
theorem copies : ∃ B : ℕ → Finset ℕ,
    (∀ j, B j ⊆ Ico (2^j) (2^(j+1))) ∧
    (∀ j, IsSidon (B j : Set ℕ)) ∧
    (∀ j, 16 ≤ j → 2^j ≤ 64*(B j).card^2) ∧
    ∀ r, B (2*r+1) = (B (2*r)).image (fun x => x+2^(2*r)) := by
  have hex (j : ℕ) : ∃ S : Finset ℕ,
      S ⊆ Ico (2^j) (2^(j+1)) ∧ IsSidon (S : Set ℕ) ∧
      (6 ≤ j → 2^j ≤ 32*S.card^2) := by
    by_cases hj : 6 ≤ j
    · obtain ⟨S,h₁,h₂,h₃⟩ := Rulers.block hj
      exact ⟨S,h₁,h₂,fun _ => h₃⟩
    · exact ⟨∅,empty_subset _,by simp [IsSidon],fun h => (hj h).elim⟩
  choose S hs hsid hd using hex
  let B := fun j : ℕ => if j % 2 = 0 then S j
    else (S (j-1)).image (fun x => x+2^(j-1))
  have even (r : ℕ) : B (2*r) = S (2*r) := by simp [B]
  have odd (r : ℕ) : B (2*r+1) = (S (2*r)).image (fun x => x+2^(2*r)) := by
    simp [B,Nat.add_mod]
  have cases' (j : ℕ) : ∃ r, j=2*r ∨ j=2*r+1 := ⟨j/2,by omega⟩
  refine ⟨B,?_,?_,?_,fun r => by rw [odd,even]⟩
  · intro j
    obtain ⟨r,rfl|rfl⟩ := cases' j
    · rw [even]; exact hs _
    rw [odd]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have hh := hs _ hy
    simp only [mem_Ico,pow_succ] at hh ⊢
    omega
  · intro j
    obtain ⟨r,rfl|rfl⟩ := cases' j
    · rw [even]; exact hsid _
    · rw [odd]; exact sidon_shift _ (hsid _) _
  · intro j hj
    obtain ⟨r,rfl|rfl⟩ := cases' j
    · rw [even]
      have := hd (2*r) (by omega)
      omega
    · have inj : Function.Injective (fun x : ℕ => x+2^(2*r)) :=
        fun _ _ h => Nat.add_right_cancel h
      rw [odd,card_image_of_injective _ inj,pow_succ]
      have := hd (2*r) (by omega)
      omega
end RulerObstruction




namespace RulerObstruction
open Finset

lemma packing (B F : Finset ℕ) (h : IsSidon (B : Set ℕ)) (T t m : ℕ)
    (hM : T+F.card < m*m) (hB : t*(2*m) ≤ B.card)
    (E : Finset (ℕ × ℕ))
    (hE : ∀ x ∈ B, ∀ y ∈ B, x < y → T ≤ y-x → y-x ∈ F ∨ (x,y) ∈ E) :
    ∃ P ⊆ E, (∀ e ∈ P, ∀ f ∈ P, e ≠ f → e.2 ≤ f.1 ∨ f.2 ≤ e.1) ∧
      P.card = t := by
  classical
  let f := B.orderEmbOfFin rfl
  have ix (i : Fin t) (a : Fin m) : i.val*(2*m)+m+a.val < B.card := by
    have hle := Nat.mul_le_mul_right (2*m) (show i.val+1 ≤ t from i.isLt)
    simp only [add_mul, one_mul] at hle
    omega
  let l (i : Fin t) (a : Fin m) := f ⟨i.val*(2*m)+a.val, by have := ix i a; omega⟩
  let r (i : Fin t) (a : Fin m) := f ⟨i.val*(2*m)+m+a.val, ix i a⟩
  have hl (i a) : l i a ∈ B := Finset.orderEmbOfFin_mem _ _ _
  have hr (i a) : r i a ∈ B := Finset.orderEmbOfFin_mem _ _ _
  have hlr (i a b) : l i a < r i b := by
    apply f.strictMono
    change i.val*(2*m)+a.val < i.val*(2*m)+m+b.val
    omega
  have hrl (i j : Fin t) (hij : i < j) (a b) : r i a < l j b := by
    apply f.strictMono
    change i.val*(2*m)+m+a.val < j.val*(2*m)+b.val
    have hle := Nat.mul_le_mul_right (2*m) (show i.val+1 ≤ j.val from hij)
    simp only [add_mul, one_mul] at hle
    omega
  have good (i : Fin t) : ∃ a b, (l i a,r i b) ∈ E := by
    let g (q : Fin m × Fin m) := r i q.2 - l i q.1
    have hinj : Function.Injective g := by
      rintro ⟨a,b⟩ ⟨u,v⟩ he
      change r i b - l i a = r i v - l i u at he
      have ha := hlr i a b
      have hu := hlr i u v
      rcases h _ (hr i b) _ (hr i v) _ (hl i u) _ (hl i a) (by omega) with ⟨hb,ha'⟩|hh
      · have h1 := congrArg Fin.val (f.injective hb)
        have h2 := congrArg Fin.val (f.injective ha')
        change i.val*(2*m)+m+b.val = i.val*(2*m)+m+v.val at h1
        change i.val*(2*m)+u.val = i.val*(2*m)+a.val at h2
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      · omega
    by_contra! hn
    have sub : univ.image g ⊆ range T ∪ F := by
      intro z hz
      obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hz
      by_cases hh : r i b - l i a < T
      · exact mem_union_left _ (mem_range.mpr hh)
      · exact mem_union_right _ ((hE _ (hl i a) _ (hr i b) (hlr i a b)
            (Nat.le_of_not_gt hh)).resolve_right (hn a b))
    have ht := (card_le_card sub).trans (card_union_le (range T) F)
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod,
        Fintype.card_fin, card_range] at ht
    omega
  choose a b hab using good
  let p (i : Fin t) := (l i (a i),r i (b i))
  have sep (i j : Fin t) (hij : i < j) : (p i).2 < (p j).1 := hrl i j hij _ _
  have hs : StrictMono (fun i => (p i).1) := fun i j hij =>
    (hlr i _ _).trans (sep i j hij)
  have hi : Function.Injective p := fun i j he => hs.injective (congrArg Prod.fst he)
  refine ⟨univ.image p, ?_, ?_, by simp [card_image_of_injective _ hi]⟩
  · rintro _ hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hab i
  · intro e he f' hf hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    rcases lt_or_gt_of_ne (show i ≠ j from fun h => hn (congrArg p h)) with hh|hh
    · exact Or.inl (sep i j hh).le
    · exact Or.inr (sep j i hh).le

end RulerObstruction



namespace RulerObstruction
open Filter Finset
lemma big (k : ℕ) : ∃ r : ℕ, 8 ≤ r ∧ 1280*(2*r+2)^k < 2^r := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ) < 2 by norm_num)
  obtain ⟨r,hr,he⟩ := ((eventually_ge_atTop (8:ℕ)).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/(1280*4^k) by positivity)))).exists
  refine ⟨r, hr, ?_⟩
  have hx := (div_lt_div_iff₀ (show (0:ℝ)<2^r by positivity)
    (show (0:ℝ)<1280*4^k by positivity)).mp he
  have hh : 1280*(4*r)^k < 2^r := by
    have hh' : (1280:ℝ)*(4*r)^k < 2^r := by rw [mul_pow]; nlinarith only [hx]
    exact_mod_cast hh'
  exact lt_of_le_of_lt (by gcongr; omega) hh

lemma obstacle (B F : Finset ℕ) (hs : IsSidon (B : Set ℕ)) (E : Finset (ℕ × ℕ))
    (q x k c : ℕ) (hx : 1 ≤ x) (hq : 0 < q) (hd : q ≤ 8*B.card)
    (hF : F.card ≤ B.card*x^k)
    (hE : ∀ u ∈ B, ∀ v ∈ B, u < v → q*x^2 ≤ v-u → v-u ∈ F ∨ (u,v) ∈ E)
    (hp : ∀ P ⊆ E, (∀ e ∈ P, ∀ f ∈ P, e ≠ f → e.2 ≤ f.1 ∨ f.2 ≤ e.1) →
      P.card < x^c) : q ≤ 1280*x^(2*c+k+2) := by
  let L := q*x^2 + F.card
  let m := L.sqrt+1
  have hsmall : B.card ≤ (x^c)*(2*m) := by
    by_contra! hn
    obtain ⟨P,hpE,hdis,he⟩ := packing B F hs (q*x^2) (x^c) m
      (Nat.lt_succ_sqrt L) hn.le E hE
    have := hp P hpE hdis
    omega
  have hm : m^2 ≤ 4*(L+1) := by
    unfold m
    nlinarith [Nat.sqrt_le L]
  have hpos : 0 < B.card := by omega
  have hL : L+1 ≤ 10*B.card*x^(k+2) := by
    have h1 : q*x^2 ≤ (8*B.card)*x^(k+2) :=
      Nat.mul_le_mul hd (Nat.pow_le_pow_right hx (by omega))
    have h2 := hF.trans (Nat.mul_le_mul_left B.card
      (Nat.pow_le_pow_right hx (show k ≤ k+2 by omega)))
    have h3 : 0 < B.card*x^(k+2) := by positivity
    unfold L
    nlinarith only [h1,h2,h3]
  have hb : B.card * B.card ≤ B.card*(160*x^(2*c+k+2)) := calc
    _ ≤ ((x^c)*(2*m))^2 := by simpa [pow_two] using Nat.mul_le_mul hsmall hsmall
    _ = 4*(x^c)^2*m^2 := by ring
    _ ≤ 4*(x^c)^2*(4*(10*B.card*x^(k+2))) :=
      Nat.mul_le_mul_left _ (hm.trans (Nat.mul_le_mul_left _ hL))
    _ = _ := by rw [show 2*c+k+2=c*2+(k+2) by omega, pow_add x (c*2),pow_mul]; ring
  have hh := Nat.le_of_mul_le_mul_left hb hpos
  omega
end RulerObstruction


open RulerObstruction in
theorem OMA.disproof : ¬ (OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R1_H1_R1_H1_R1.H2) := by
  intro hh
  obtain ⟨B,hsub,hs,hd,hdup⟩ := copies
  have hden (j : ℕ) (hj : 16 ≤ j) : 2^j ≤ (B j).card^2*(j+1)^(2*(0+1)) := by
    have hj' : 64 ≤ (j+1)^2 := by nlinarith
    simpa [mul_comm] using (hd j hj).trans (Nat.mul_le_mul_right ((B j).card^2) hj')
  obtain ⟨k,c,hall⟩ := hh B 0 16 hsub hs hden
  obtain ⟨r,hr,hbig⟩ := big (2*c+k+2)
  let j := 2*r+1
  obtain ⟨F,E,h⟩ := hall j
  have hj : 16 ≤ j := by unfold j; omega
  obtain ⟨hf,hp,he⟩ := h j hj le_rfl
  have hd' : 2^r ≤ 8*(B j).card := by
    have h1 := (Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show r*2 ≤ j by unfold j; omega)).trans (hd j hj)
    rw [pow_mul] at h1
    nlinarith
  have hE : ∀ u ∈ B j, ∀ v ∈ B j, u < v → 2^r*(j+1)^2 ≤ v-u →
      v-u ∈ F j ∨ (u,v) ∈ E j := by
    intro u hu v hv huv hdv
    have eqj : j/2 = r := by unfold j; omega
    have heq : B j = _ := hdup r
    obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp (heq ▸ hu)
    obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp (heq ▸ hv)
    exact he (2*r) (by unfold j; omega) a ha b hb v hv u hu (by omega) huv
      (by omega) (by simpa only [eqj] using hdv)
  exact hbig.not_ge (obstacle (B j) (F j) (hs j) (E j) (2^r) (j+1) k c
    (by omega) (by positivity) hd' hf hE hp)
