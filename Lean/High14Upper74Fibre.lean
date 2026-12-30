import High14LowerThree
import High14LowerFull
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels
namespace TwoFibre
variable {A B V : Finset (Fin n)} {z h k : Fin n}

def Complete (A : Finset (Fin n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y

private lemma omit_one (D : Three14 G U V z) (hh : h ∈ N G z ∩ U)
    (sub : A ⊆ slot G V z h) (cl : Complete G A) {x : Fin n} (hx : x ∈ A) :
    Safe G (N G z ∪ A.erase x) := by
  intro q hq inc
  obtain ⟨a,aq,miss⟩ := escapes_neighbor G z q hq
  have aa := (mem_union.mp (inc aq)).resolve_left (fun e => miss ((memN G).mp e))
  have an := sub (mem_of_mem_erase aa)
  obtain ⟨w,wq,no⟩ := escapes_neighbor G x q hq
  rcases mem_union.mp (inc wq) with nw|aw
  · have wa : w ≠ a := fun e => (mem_sdiff.mp (mem_filter.mp an).1).2 (e ▸ nw)
    have wh := slot_own G an nw (hq.1.1 aq wq wa.symm)
    exact no (wh.symm ▸ slot_adj G (sub hx))
  exact no (cl x hx w (mem_of_mem_erase aw) (mem_erase.mp aw).1.symm)

private lemma must_cross (D : Three14 G U V z) (hk : h ≠ k)
    (sa : A ⊆ slot G V z h) (sb : B ⊆ slot G V z k)
    (szA : A.card = 2) (szB : B.card = 2)
    (aok : Safe G (N G z ∪ A)) (bok : Safe G (N G z ∪ B)) :
    ∃ q, G.IsBigMaximalClique q ∧ q ⊆ A ∪ B ∧
      ∃ x ∈ A, ∃ y ∈ B, x ∈ q ∧ y ∈ q ∧ ∃ w ∈ q, w ≠ x ∧ w ≠ y := by
  have da := (slot_disjoint G V z h).mono (Subset.refl (N G z)) sa
  have db := (slot_disjoint G V z k).mono (Subset.refl (N G z)) sb
  have dab := (slots_apart G V z hk).mono sa sb
  have d : Disjoint (N G z) (A ∪ B) := disjoint_union_right.mpr ⟨da,db⟩
  have big : 14 ≤ (N G z ∪ (A ∪ B)).card := by
    rw [card_union_of_disjoint d,card_union_of_disjoint dab,D.hd,szA,szB]
  obtain ⟨q,hq,inc⟩ := large_set G (d := 13) D.bad _ big
  obtain ⟨x,xa,xq⟩ : ∃ x ∈ A, x ∈ q := by
    by_contra! none
    apply bok q hq
    intro w wq
    rcases mem_union.mp (inc wq) with wn|wa
    · exact mem_union_left _ wn
    exact mem_union_right _ ((mem_union.mp wa).resolve_left (fun hw => none w hw wq))
  obtain ⟨y,yb,yq⟩ : ∃ y ∈ B, y ∈ q := by
    by_contra! none
    apply aok q hq
    intro w wq
    rcases mem_union.mp (inc wq) with wn|wa
    · exact mem_union_left _ wn
    exact mem_union_right _ ((mem_union.mp wa).resolve_right (fun hw => none w hw wq))
  have xy : x ≠ y := fun e => hk (slot_unique G (sa xa) (e.symm ▸ sb yb))
  have ext := extra_vertex G hq xq yq xy (D.no x (mem_sdiff.mp (mem_filter.mp (sa xa)).1).1 y
    (mem_sdiff.mp (mem_filter.mp (sb yb)).1).1)
  refine ⟨q,hq,?_,x,xa,y,yb,xq,yq,ext⟩
  intro w wq
  refine (mem_union.mp (inc wq)).resolve_left ?_
  intro wn
  have wx : w ≠ x := fun e => (mem_sdiff.mp (mem_filter.mp (sa xa)).1).2 (e ▸ wn)
  have wy : w ≠ y := fun e => (mem_sdiff.mp (mem_filter.mp (sb yb)).1).2 (e ▸ wn)
  exact hk ((slot_own G (sa xa) wn (hq.1.1 xq wq wx.symm)).symm.trans
    (slot_own G (sb yb) wn (hq.1.1 yq wq wy.symm)))

lemma two_incomplete (D : Three14 G U V z) (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U)
    (hk : h ≠ k) (sa : A ⊆ slot G V z h) (sb : B ⊆ slot G V z k)
    (na : ¬ Complete G A) (nb : ¬ Complete G B) : False := by
  unfold Complete at na nb
  push Not at na nb
  obtain ⟨x,hx,y,hy,xy,no⟩ := na
  obtain ⟨s,hs,t,ht,st,miss⟩ := nb
  have aa : ({x,y} : Finset (Fin n)) ⊆ slot G V z h :=
    insert_subset (sa hx) (singleton_subset_iff.mpr (sa hy))
  have bb : ({s,t} : Finset (Fin n)) ⊆ slot G V z k :=
    insert_subset (sb hs) (singleton_subset_iff.mpr (sb ht))
  have ind (a b : Fin n) (ab : ¬ G.Adj a b) :
      ∀ u ∈ ({a,b} : Finset (Fin n)), ∀ v ∈ ({a,b} : Finset (Fin n)), ¬ G.Adj u v := by
    simp only [mem_insert,mem_singleton]
    rintro u (rfl|rfl) v (rfl|rfl) uv
    · exact uv.ne rfl
    · exact ab uv
    · exact ab uv.symm
    exact uv.ne rfl
  obtain ⟨q,hq,inc,u,ua,v,vb,uq,vq,w,wq,wu,wv⟩ :=
    must_cross G D hk aa bb (card_pair xy) (card_pair st)
      (independent14 G D hh aa (ind x y no)) (independent14 G D kk bb (ind s t miss))
  rcases mem_union.mp (inc wq) with wa|wb
  · exact ind x y no w wa u ua (hq.1.1 wq uq wu)
  exact ind s t miss w wb v vb (hq.1.1 wq vq wv)

private lemma universal (D : Three14 G U V z) (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U)
    (hk : h ≠ k) (sa : A ⊆ slot G V z h) (sb : B ⊆ slot G V z k)
    (szA : A.card = 3) (szB : B.card = 3) (ca : Complete G A) (cb : Complete G B)
    {a : Fin n} (ha : a ∈ A) (all : ∀ x ∈ A.erase a, ∀ y ∈ B, G.Adj x y) : False := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨q,hq,inc,_⟩ := must_cross G D hk ((erase_subset a _).trans sa)
    ((erase_subset b _).trans sb) (by rw [card_erase_of_mem ha,szA])
    (by rw [card_erase_of_mem hb,szB]) (omit_one G D hh sa ca ha) (omit_one G D kk sb cb hb)
  obtain ⟨w,wq,miss⟩ := escapes_neighbor G b q hq
  rcases mem_union.mp (inc wq) with wa|wb
  · exact miss (all w wa b hb).symm
  exact miss (cb b hb w (mem_of_mem_erase wb) (mem_erase.mp wb).1.symm)


private lemma pair_good (D : Three14 G U V z) (hh : h ∈ N G z ∩ U)
    (sa : A ⊆ slot G V z h) (szA : A.card = 3) (ca : Complete G A)
    {x y : Fin n} (xa : x ∈ A) (ya : y ∈ A) (xy : x ≠ y) :
    Safe G (N G z ∪ {x,y}) := by
  have sub : ({x,y} : Finset (Fin n)) ⊆ A := insert_subset xa (singleton_subset_iff.mpr ya)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (A \ {x,y}).card by
    rw [card_sdiff_of_subset sub,szA,card_pair xy]; decide)
  obtain ⟨wa,no⟩ := mem_sdiff.mp hw
  have inc : ({x,y} : Finset (Fin n)) ⊆ A.erase w := by
    intro t ht
    exact mem_erase.mpr ⟨fun e => no (e ▸ ht),sub ht⟩
  exact fun q hq s => omit_one G D hh sa ca wa q hq (s.trans (union_subset_union (Subset.refl _) inc))

private lemma matching (D : Three14 G U V z) (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U)
    (hk : h ≠ k) (sa : A ⊆ slot G V z h) (sb : B ⊆ slot G V z k)
    (szA : A.card = 3) (szB : B.card = 3) (ca : Complete G A) (cb : Complete G B)
    {a a' b b' : Fin n} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B)
    (aa : a ≠ a') (bb : b ≠ b') (no : ¬ G.Adj a b) (no' : ¬ G.Adj a' b') : False := by
  have pa := pair_good G D hh sa szA ca ha ha' aa
  have pb := pair_good G D kk sb szB cb hb hb' bb
  have ac : ({a,a'} : Finset (Fin n)) ⊆ slot G V z h :=
    insert_subset (sa ha) (singleton_subset_iff.mpr (sa ha'))
  have bc : ({b,b'} : Finset (Fin n)) ⊆ slot G V z k :=
    insert_subset (sb hb) (singleton_subset_iff.mpr (sb hb'))
  obtain ⟨q,hq,inc,x,xa,y,yb,xq,yq,w,wq,wx,wy⟩ :=
    must_cross G D hk ac bc (card_pair aa) (card_pair bb) pa pb
  have forbidden : ¬ (a ∈ q ∧ b ∈ q) := fun p => no (hq.1.1 p.1 p.2
    (fun e => hk (slot_unique G (sa ha) (e.symm ▸ sb hb))))
  have forbidden' : ¬ (a' ∈ q ∧ b' ∈ q) := fun p => no' (hq.1.1 p.1 p.2
    (fun e => hk (slot_unique G (sa ha') (e.symm ▸ sb hb'))))
  have qw := inc wq
  simp only [mem_union,mem_insert,mem_singleton] at qw xa yb
  rcases xa with rfl|rfl <;> rcases yb with rfl|rfl <;>
    rcases qw with (rfl|rfl)|(rfl|rfl) <;> tauto

lemma two_complete (D : Three14 G U V z) (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U)
    (hk : h ≠ k) (sa : A ⊆ slot G V z h) (sb : B ⊆ slot G V z k)
    (szA : A.card = 3) (szB : B.card = 3) (ca : Complete G A) (cb : Complete G B) : False := by
  by_cases miss : ∃ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b
  · obtain ⟨a,ha,b,hb,ab⟩ := miss
    by_cases another : ∃ x ∈ A.erase a, ¬ G.Adj x b
    · obtain ⟨x,xm,xb⟩ := another
      obtain ⟨xa,hx⟩ := mem_erase.mp xm
      apply universal G D kk hh hk.symm sb sa szB szA cb ca hb
      intro y ym t ht
      obtain ⟨yb,hy⟩ := mem_erase.mp ym
      by_contra no
      have ty : ¬ G.Adj t y := fun q => no q.symm
      by_cases tx : t = x
      · subst t
        exact matching G D hh kk hk sa sb szA szB ca cb ha hx hb hy xa.symm yb.symm ab ty
      exact matching G D hh kk hk sa sb szA szB ca cb hx ht hb hy (Ne.symm tx) yb.symm xb ty
    push Not at another
    apply universal G D hh kk hk sa sb szA szB ca cb ha
    intro x xm y hy
    by_cases yb : y = b
    · exact yb.symm ▸ another x xm
    by_contra no
    exact matching G D hh kk hk sa sb szA szB ca cb ha (mem_of_mem_erase xm) hb hy
      (mem_erase.mp xm).1.symm (Ne.symm yb) ab no
  push Not at miss
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  exact universal G D hh kk hk sa sb szA szB ca cb ha
    (fun x hx => miss x (mem_of_mem_erase hx))

end TwoFibre
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.TwoFibre.two_incomplete
#print axioms E151Next.Frontier14.Slope.TwoFibre.two_complete
