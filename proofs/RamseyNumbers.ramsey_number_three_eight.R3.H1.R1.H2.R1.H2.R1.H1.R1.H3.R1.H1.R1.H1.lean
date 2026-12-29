import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

-- Step RamseyNumbers.ramsey_number_three_eight.R3.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction RamseyNumbers.ramsey_number_three_eight.R3.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1
-- Credit: @caolvchong218
-- H1 := ∃ A : Fin 1319 → SimpleGraph (Fin 15),     ∀ (D : SimpleGraph (Fin 15)) [DecidableRel D.Adj],       D.CliqueFree 3 → Dᶜ.CliqueFree 6 → D.edgeFinset.card = 30 → D.minDegree = 2 →       ∃ i, Nonempty (A i ≃g D)

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a579756c3f9f31f6bdc5e221f3cfbef38c750ad/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H1.R1.H1.lean (via LTS Wiki)
-- Step RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H1.R1.H1: hypothesis H1 of reduction RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H1.R1
-- Credit: @bdolan02
-- Graver and Yackel's bound for 17 vertices, used in @lfzax's reduction.
-- We use the Fin 17 certificate through density_done by @Deldor14,
-- in the shorter version by @hafidh561 from
-- https://github.com/lefttosolve2/open-math-agents/pull/146263.
-- The neighbourhood argument was adapted from @TheWaler.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3340da1c1a3ab6b508db6296740bcbc66e518d9f/proofs/RamseyNumbers.ramsey_number_three_seven.R1.H2.R1.H1.lean (via LTS Wiki)
-- Original submission: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/5749
-- Here we transport the bound to K on any 17-element type.

/- The finite encoding, root splitting and normalized 12-vertex cores
below are reused from the credited density proof. The two-contact case,
orbit cover and transfer to isomorphism classes are for this step. -/

open SimpleGraph
namespace OMA.Enum1319

private def bits : List Bool → Nat
  | [] => 0
  | b::bs => 2 * bits bs + b.toNat

private theorem bits_append (a b : List Bool) : bits (a ++ b) = bits a + 2 ^ a.length * bits b := by
  induction a with
  | nil => simp [bits]
  | cons c a ih => simp [bits, ih, pow_succ]; ring

private theorem bits_replicate_false (n : Nat) : bits (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bits, ih]

private theorem bits_replicate_true (n : Nat) : bits (List.replicate n true) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bits, pow_succ]; omega

private def encode {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : List V → List Nat
  | [] => []
  | v::vs => bits (vs.map fun x => decide (G.Adj v x)) :: encode G vs

private def shifted : List Nat → List Nat
  | [] => []
  | s::ss => 2 ^ ss.length * s :: shifted ss

private def attach (blocks base : List Nat) : List Nat :=
  (2 ^ blocks.length - 1) :: (shifted blocks ++ base)

private theorem contacts {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (front base : List V) (hi : ∀ x ∈ front, ∀ y ∈ front, ¬ G.Adj x y) :
    encode G (front ++ base) =
      shifted (front.map fun x => bits (base.map fun y => decide (G.Adj x y))) ++ encode G base := by
  induction front with
  | nil => rfl
  | cons a as ih =>
    have nh (x) (hx : x∈as) := hi a (by simp) x (by simp [hx])
    have nils : as.map (fun x => decide (G.Adj a x)) = List.replicate as.length false := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by simp, fun x hx => by obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx; simp [nh b hb]⟩
    simp [encode, shifted, bits_append, nils, bits_replicate_false,
      ih (fun x hx y hy => hi x (by simp [hx]) y (by simp [hy]))]

private theorem root_encoding {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (front base : List V) (hfront : ∀ x∈front, G.Adj r x)
    (hbase : ∀ x∈base, ¬ G.Adj r x) (ht : G.CliqueFree 3) :
    encode G (r::front++base) = attach
      (front.map fun x => bits (base.map fun y => decide (G.Adj x y))) (encode G base) := by
  have hf : front.map (fun x => decide (G.Adj r x)) = List.replicate front.length true := by
    apply List.eq_replicate_iff.mpr
    exact ⟨by simp, fun x hx => by obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx; simp [hfront b hb]⟩
  have hb : base.map (fun x => decide (G.Adj r x)) = List.replicate base.length false := by
    apply List.eq_replicate_iff.mpr
    exact ⟨by simp, fun x hx => by obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx; simp [hbase b hb]⟩
  have hi (x) (hx : x ∈ front) (y) (hy : y ∈ front) (h : G.Adj x y) : False :=
    G.isIndepSet_neighborSet_of_triangleFree ht r (hfront x hx) (hfront y hy) h.ne h
  simp [encode, attach, bits_append, hf, hb, bits_replicate_false, contacts G front base hi]
  have := bits_replicate_true front.length
  omega

private def mark {V : Type*} [DecidableEq V] (vs : List V) (s : Finset V) : Nat :=
  bits (vs.map fun x => decide (x ∈ s))

private theorem bit_form (b : Bool) (n : Nat) : Nat.bit b n = 2 * n + b.toNat := by
  cases b <;> simp [Nat.bit, Nat.two_mul]

private theorem and_mask {V : Type*} (vs : List V) (f g : V → Bool) :
    bits (vs.map f) &&& bits (vs.map g) = 0 ↔ ∀ x ∈ vs, f x = true → g x = false := by
  induction vs with
  | nil => simp [bits]
  | cons a l ih =>
    simp only [List.map_cons, bits, ← bit_form, Nat.land_bit, List.forall_mem_cons]
    rw [bit_form]
    cases f a <;> cases g a <;> simp [ih]

private def ind0 (p : Nat × Nat) : Nat × Nat := (2*p.1,p.2)
private def ind1 (p : Nat × Nat) : Nat × Nat := (2*p.1+1,p.2+1)

private def inds : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | m::rows =>
    let t := inds rows
    t.map ind0 ++ (t.filter fun p => m &&& p.1 == 0).map ind1

private theorem mark_congr {V : Type*} [DecidableEq V] (vs : List V) (s t : Finset V)
    (h : ∀ x∈vs, x∈s ↔ x∈t) : mark vs s = mark vs t := by
  unfold mark
  congr 1
  exact List.map_congr_left (fun x hx => by simp only [h x hx])

private theorem inds_sound {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (vs : List V) (hn : vs.Nodup) {p : Nat × Nat} (hp : p ∈ inds (encode G vs)) :
    ∃ S : Finset V, S ⊆ vs.toFinset ∧ Gᶜ.IsClique (S : Set V) ∧ p = (mark vs S,S.card) := by
  induction vs generalizing p with
  | nil =>
    simp [encode,inds] at hp
    exact ⟨∅,by simp,by simp,by simp [hp,mark,bits]⟩
  | cons a l ih =>
    have hn' := List.nodup_cons.mp hn
    simp only [encode,inds,List.mem_append,List.mem_map,List.mem_filter] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,⟨hq,hd⟩,rfl⟩
    · obtain ⟨S,hS,hI,rfl⟩ := ih hn'.2 hq
      have ha : a ∉ S := fun h => hn'.1 (List.mem_toFinset.mp (hS h))
      exact ⟨S,by simpa using hS.trans (Finset.subset_insert a _),hI,by simp [ind0,mark,bits,ha]⟩
    · obtain ⟨S,hS,hI,rfl⟩ := ih hn'.2 hq
      have ha : a ∉ S := fun h => hn'.1 (List.mem_toFinset.mp (hS h))
      have hz := (and_mask l (fun x => decide (G.Adj a x)) (fun x => decide (x∈S))).mp (beq_iff_eq.mp hd)
      have hi : Gᶜ.IsClique (insert a S : Finset V) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem ha]
        refine ⟨hI,fun x hx => ⟨?_,?_⟩⟩
        · exact fun e => ha (e ▸ hx)
        · intro adj
          have := hz x (List.mem_toFinset.mp (hS hx)) (by simpa using adj)
          exact (of_decide_eq_false this) hx
      have hm := mark_congr l (insert a S) S (by intro x hx; simp [show x ≠ a from fun e => hn'.1 (e ▸ hx)])
      refine ⟨insert a S, by simpa using Finset.insert_subset_insert a hS, hi, ?_⟩
      simp [ind1,mark,bits,Finset.card_insert_of_notMem ha] at hm ⊢
      omega

private theorem inds_complete {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (vs : List V) (hn : vs.Nodup) (S : Finset V) (hS : S ⊆ vs.toFinset) (hI : Gᶜ.IsClique (S : Set V)) :
    (mark vs S,S.card) ∈ inds (encode G vs) := by
  induction vs generalizing S with
  | nil =>
    have e : S=∅ := Finset.subset_empty.mp (by simpa using hS)
    simp [e,encode,inds,mark,bits]
  | cons a l ih =>
    have hn' := List.nodup_cons.mp hn
    simp only [encode,inds,List.mem_append,List.mem_map,List.mem_filter]
    by_cases ha : a ∈ S
    · let T := S.erase a
      have hT : T ⊆ l.toFinset := by
        intro x hx
        have m := Finset.mem_erase.mp hx
        have h := List.mem_cons.mp (List.mem_toFinset.mp (hS m.2))
        exact List.mem_toFinset.mpr (h.resolve_left m.1)
      have hI' := hI.subset (show (T : Set V) ⊆ (S : Set V) from Finset.erase_subset ..)
      have hmark := mark_congr l S T (by intro x hx; simp [T,show x≠a from fun e => hn'.1 (e ▸ hx)])
      have hcard : T.card + 1 = S.card := Finset.card_erase_add_one ha
      right
      refine ⟨(mark l T,T.card),⟨ih hn'.2 T hT hI', ?_⟩,?_⟩
      · apply beq_iff_eq.mpr
        apply (and_mask l (fun x => decide (G.Adj a x)) (fun x => decide (x∈T))).mpr
        intro x _ hx
        apply decide_eq_false
        intro hm
        have hmem := Finset.mem_erase.mp hm
        exact (hI ha hmem.2 hmem.1.symm).2 (of_decide_eq_true hx)
      · simp [ind1,mark,bits,ha,hcard] at hmark ⊢
        omega
    · have hT : S ⊆ l.toFinset := by
        intro x hx
        have h := List.mem_cons.mp (List.mem_toFinset.mp (hS hx))
        exact List.mem_toFinset.mpr (h.resolve_left (fun e => ha (e ▸ hx)))
      exact Or.inl ⟨_,ih hn'.2 S hT hI,by simp [ind0,mark,bits,ha]⟩


private def countBits : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => (x%2) + countBits n (x/2)

private def bump (m : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => (x+m%2)::bump (m/2) xs

private def degrees : List Nat → List Nat
  | [] => []
  | m::ms => countBits ms.length m :: bump m (degrees ms)

private def sizeAt {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (x : V) :=
  (vs.filter fun y => decide (G.Adj x y)).length

private theorem half_step (x : Nat) : (2*x+1)/2=x := by omega

private theorem count_map {V : Type*} (vs : List V) (f : V → Bool) :
    countBits vs.length (bits (vs.map f)) = (vs.filter f).length := by
  induction vs with
  | nil => rfl
  | cons a l ih =>
    cases ha : f a <;> simp [countBits,bits,ha,ih,half_step]
    omega

private theorem bump_map {V : Type*} (vs : List V) (f : V → Bool) (d : V → Nat) :
    bump (bits (vs.map f)) (vs.map d) = vs.map (fun x => d x + (f x).toNat) := by
  induction vs with
  | nil => rfl
  | cons a l ih => cases ha : f a <;> simp [bump,bits,ha,ih,half_step]

private theorem encode_length {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) :
    (encode G vs).length=vs.length := by induction vs with | nil => rfl | cons a as ih => simp [encode,ih]

private theorem degrees_encode {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) :
    degrees (encode G vs) = vs.map (sizeAt G vs) := by
  induction vs with
  | nil => rfl
  | cons a l ih =>
    simp only [encode,degrees,encode_length,count_map,ih,bump_map,List.map_cons,List.cons.injEq]
    refine ⟨by simp [sizeAt], List.map_congr_left ?_⟩
    intro x _
    by_cases h : G.Adj a x <;> simp [sizeAt,h,G.adj_comm x a]

private theorem sizeAt_finset {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {vs : List V} (hn : vs.Nodup) (x : V) :
    sizeAt G vs x = (vs.toFinset.filter (G.Adj x)).card := by
  have h := List.toFinset_filter vs (fun y => decide (G.Adj x y))
  simp only [decide_eq_true_eq] at h
  rw [← h, List.toFinset_card_of_nodup (hn.filter _)]
  rfl


private def Small {V : Type*} (G : SimpleGraph V) (A : Finset V) (k : Nat) :=
  ∀ I ⊆ A, Gᶜ.IsClique (I : Set V) → I.card < k

private theorem row_mark {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (base : List V) (x : V) :
    bits (base.map fun y => decide (G.Adj x y)) = mark base (base.toFinset.filter (G.Adj x)) := by
  unfold mark
  congr 1
  exact List.map_congr_left (fun y hy => by simp [hy])

private theorem neighbors_small {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (A : Finset V) (x : V) :
    Gᶜ.IsClique ((A.filter (G.Adj x) : Finset V) : Set V) := by
  rw [G.isClique_compl]
  intro y hy z hz hn
  exact G.isIndepSet_neighborSet_of_triangleFree ht x (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2 hn

private theorem degrees_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (A : Finset V) (k : Nat) (hs : Small G A k)
    (l : List V) (hn : l.Nodup) (hsub : l.toFinset ⊆ A) :
    (degrees (encode G l)).all (· < k) = true := by
  rw [degrees_encode, List.all_eq_true]
  intro y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  simp only [decide_eq_true_eq, sizeAt_finset G hn]
  exact hs _ ((Finset.filter_subset _ _).trans hsub) (neighbors_small G ht _ x)

private def okContacts (k : Nat) (isets : List (Nat × Nat)) (cs : List Nat) : Bool :=
  isets.all fun p => p.2 + (cs.filter fun v => v &&& p.1 == 0).length < k

private theorem ok_contacts {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (k : Nat) (hs : Small G A k) (front base : List V)
    (hn : (front++base).Nodup) (hsub : (front++base).toFinset ⊆ A)
    (hi : Gᶜ.IsClique (front.toFinset : Set V)) :
    okContacts k (inds (encode G base)) (front.map fun x => bits (base.map fun y => decide (G.Adj x y))) := by
  rw [okContacts,List.all_eq_true]
  intro q hq
  obtain ⟨hh,hb,hd⟩ := List.nodup_append.mp hn
  obtain ⟨S,hS,hI,rfl⟩ := inds_sound G base hb hq
  let pred (v : V) : Bool := bits (base.map fun y => decide (G.Adj v y)) &&& mark base S == 0
  let F := front.filter pred
  have hF (x) (hx : x∈F) : x∈front := (List.mem_filter.mp hx).1
  have sep (x) (hx : x∈F) (y) (hy : y∈S) : Gᶜ.Adj x y := by
    have hx' := List.mem_filter.mp hx
    have hy' := List.mem_toFinset.mp (hS hy)
    have neq : x ≠ y := hd x hx'.1 y hy'
    exact ⟨neq,fun ha => by
      have e := (and_mask base (fun z => decide (G.Adj x z)) (fun z => decide (z ∈ S))).mp
        (beq_iff_eq.mp hx'.2) y hy' (by simpa using ha)
      exact of_decide_eq_false e hy⟩
  have sub : F.toFinset ∪ S ⊆ A := by
    apply Finset.union_subset
    · exact fun x hx => hsub (by simp [hF x (List.mem_toFinset.mp hx)])
    · exact fun x hx => hsub (by simp [List.mem_toFinset.mp (hS hx)])
  have together : Gᶜ.IsClique ((F.toFinset ∪ S : Finset V) : Set V) := by
    rw [Finset.coe_union, SimpleGraph.IsClique, Set.pairwise_union]
    refine ⟨hi.subset ?_,hI,?_⟩
    · exact fun x hx => List.mem_toFinset.mpr (hF x (List.mem_toFinset.mp hx))
    · intro x hx y hy _
      exact ⟨sep x (List.mem_toFinset.mp hx) y hy,(sep x (List.mem_toFinset.mp hx) y hy).symm⟩
  have dis : Disjoint F.toFinset S := Finset.disjoint_left.mpr fun x hx hy =>
    (sep x (List.mem_toFinset.mp hx) x hy).ne rfl
  have w := hs _ sub together
  rw [Finset.card_union_of_disjoint dis,List.toFinset_card_of_nodup (hh.filter _)] at w
  simp only [decide_eq_true_eq,List.filter_map,List.length_map]
  change S.card + F.length < k
  simpa only [F, Nat.add_comm S.card] using w


private theorem bit_and {α : Type*} (l : List α) (f g : α → Bool) :
    bits (l.map f) &&& bits (l.map g) = bits (l.map fun x => f x && g x) := by
  induction l with
  | nil => simp [bits]
  | cons a l ih => simp only [List.map_cons,bits,← bit_form,Nat.land_bit,ih]

private theorem bit_or {α : Type*} (l : List α) (f g : α → Bool) :
    bits (l.map f) ||| bits (l.map g) = bits (l.map fun x => f x || g x) := by
  induction l with
  | nil => simp [bits]
  | cons a l ih => simp only [List.map_cons,bits,← bit_form,Nat.lor_bit,ih]

private def compat (I : List (Nat × Nat)) (a : Nat) := bits (I.map fun p => a &&& p.1 == 0)
private def universal (I : List (Nat × Nat)) := bits (I.map fun _=>true)
private def threshold (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (j : Nat) :=
  bits (I.map fun p => decide (k≤p.2 + (acc.filter fun a => a &&& p.1 == 0).length+j))

private theorem saturated (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (j : Nat) (h : k≤j) :
    threshold k I acc j=universal I := by
  unfold threshold universal
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [decide_eq_true_eq]; omega

private theorem threshold_cons (k : Nat) (I : List (Nat × Nat)) (a : Nat) (acc : List Nat) (j : Nat) :
    threshold k I (a::acc) j = threshold k I acc j ||| (compat I a &&& threshold k I acc (j+1)) := by
  unfold threshold compat
  rw [bit_and,bit_or]
  congr 1
  apply List.map_congr_left
  intro p _
  apply Bool.eq_iff_iff.mpr
  by_cases e : a &&& p.1=0 <;> simp [e] <;> omega

private def cells (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,j => threshold k I acc j :: cells k I acc n (j+1)

private def tick (u m : Nat) : List Nat → List Nat
  | [] => []
  | a::as => (a ||| (m &&& as.headD u)) :: tick u m as

private theorem tick_cells (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (a n j : Nat) (h : k ≤ j+n) :
    tick (universal I) (compat I a) (cells k I acc n j) = cells k I (a::acc) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [cells,tick,List.cons.injEq]
    refine ⟨?_,ih (j+1) (by omega)⟩
    rw [threshold_cons]
    cases n with
    | zero => simp [cells,saturated k I acc (j+1) (by omega)]
    | succ n => rfl

private theorem can_add (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (a : Nat)
    (h : okContacts k I (a::acc)) : compat I a &&& threshold k I acc 1=0 := by
  apply (and_mask I _ _).mpr
  intro p hp e
  have b := List.all_eq_true.mp h p hp
  simp only [List.filter_cons,e,if_true,List.length_cons,decide_eq_true_eq] at b
  apply decide_eq_false
  omega

private def traverse (opts : List (Nat × Nat)) (u : Nat) (ending : List (Nat × Nat) → Bool) :
    Nat → Nat → List (Nat × Nat) → List Nat → List (List (Nat × Nat))
  | 0,_,acc,_ => if ending acc then [acc] else []
  | fuel+1,lo,acc,st => opts.flatMap fun a =>
    if lo ≤ a.1 && a.2 &&& st.headD u == 0 then
      traverse opts u ending fuel a.1 (a::acc) (tick u a.2 st) else []

private theorem traverse_complete (opts : List (Nat × Nat)) (I : List (Nat × Nat)) (k : Nat) (hk : 0<k)
    (ending : List (Nat × Nat) → Bool) (next acc : List (Nat × Nat)) (lo : Nat)
    (hc : ∀ a∈next,a∈opts) (vals : ∀ a∈next,a.2=compat I a.1)
    (hl : ∀ a∈next,lo≤a.1) (hs : next.Pairwise (fun a b => a.1 ≤ b.1))
    (hg : ∀ u w,next=u++w → okContacts k I ((u.reverse++acc).map Prod.fst)) (hf : ending (next.reverse++acc)) :
    next.reverse++acc ∈ traverse opts (universal I) ending next.length lo acc (cells k I (acc.map Prod.fst) k 1) := by
  induction next generalizing acc lo with
  | nil => simpa [traverse,hf] using hf
  | cons a rest ih =>
    simp only [List.length_cons,traverse,List.mem_flatMap]
    refine ⟨a,hc a (by simp),?_⟩
    have hd : (cells k I (acc.map Prod.fst) k 1).headD (universal I)=threshold k I (acc.map Prod.fst) 1 := by
      cases k with | zero => omega | succ k => rfl
    have an := vals a (by simp)
    have allow := can_add k I (acc.map Prod.fst) a.1 (by simpa using hg [a] rest rfl)
    simp only [hl a (by simp),decide_true,Bool.true_and,an,hd,allow,beq_self_eq_true,if_true,tick_cells k I (acc.map Prod.fst) a.1 k 1 (by omega)]
    simpa [List.append_assoc] using ih (a::acc) a.1 (fun x hx => hc x (by simp [hx]))
      (fun x hx => vals x (by simp [hx])) (List.pairwise_cons.mp hs).1 (List.pairwise_cons.mp hs).2
      (by intro u w h; simpa [List.append_assoc] using hg (a::u) w (by simp [h]))
      (by simpa [List.append_assoc] using hf)


private def contactsOf {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (base front : List V) :=
  front.map fun x => bits (base.map fun y => decide (G.Adj x y))

private def usable (k d : Nat) (base : List Nat) : List Nat :=
  ((inds base).filter fun p => d ≤ p.2+1 && p.2+1 < k).map Prod.fst

private def guardRows (k : Nat) (base : List Nat) (isets : List (Nat × Nat)) (cs : List Nat) :=
  okContacts k isets cs && (degrees (shifted cs ++ base)).all (·<k)

private def tagged (k d : Nat) (base : List Nat) :=
  (usable k d base).map fun x => (x,compat (inds base) x)

private def assemble (k d : Nat) (base : List Nat) (opts : List (Nat × Nat)) (bits0 : Nat) (lims : List Nat) :=
  let ending := fun cs : List (Nat × Nat) => (degrees (attach (cs.reverse.map Prod.fst) base)).all (d≤·)
  (traverse opts bits0 ending d 0 [] lims).map (fun cs => attach (cs.reverse.map Prod.fst) base)

private def grow (k d : Nat) (base : List Nat) : List (List Nat) :=
  assemble k d base (tagged k d base) (universal (inds base)) (cells k (inds base) [] k 1)

private theorem extension_core {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (k d : Nat) (ht : G.CliqueFree 3) (hs : Small G A k)
    (r : V) (front base : List V) (hn : (r::front++base).Nodup)
    (hall : (r::front++base).toFinset=A) (hd : front.length=d)
    (ha : ∀ x∈front,G.Adj r x) (hb : ∀ x∈base,¬G.Adj r x)
    (hcount : ∀ x∈front,d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k)
    (hmin : ∀ x∈A,d≤(A.filter (G.Adj x)).card)
    (horder : (contactsOf G base front).Pairwise (·≤·)) :
    (contactsOf G base front).length = d ∧
    (∀ x ∈ contactsOf G base front, x ∈ usable k d (encode G base)) ∧
    (∀ (u w : List Nat), contactsOf G base front = u++w →
      guardRows k (encode G base) (inds (encode G base)) u) ∧
    encode G (r::front++base) = attach (contactsOf G base front) (encode G base) := by
  let cs := contactsOf G base front
  have split := root_encoding G r front base ha hb ht
  change encode G (r::front++base) = attach cs (encode G base) at split
  have hbnd := (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.1
  have hc (s) (mem : s ∈ cs) : s ∈ usable k d (encode G base) := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    let S := base.toFinset.filter (G.Adj x)
    have row := inds_complete G base hbnd S (Finset.filter_subset ..) (neighbors_small G ht _ x)
    have m := hcount x hx
    rw [sizeAt_finset G hbnd] at m
    change bits (base.map fun y => decide (G.Adj x y)) ∈ _
    rw [row_mark]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨row,by simpa [S] using m⟩,rfl⟩
  have guard_ (u w : List Nat) (h : cs=u++w) : guardRows k (encode G base) (inds (encode G base)) u := by
    let sl := front.take u.length
    have hu : contactsOf G base sl = u := by
      change (front.take u.length).map _=u
      rw [List.map_take, show front.map _=u++w from h, List.take_left]
    have ssub := (List.take_sublist u.length front).append (List.Sublist.refl base)
    have nodup : (sl++base).Nodup := (List.nodup_cons.mp hn).2.sublist ssub
    have sub : (sl++base).toFinset ⊆ A := by
      intro x hx
      rw [← hall]
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (ssub.subset (List.mem_toFinset.mp hx)))
    have ha' (x) (hx : x∈sl) := ha x ((List.take_sublist u.length front).subset hx)
    have indep : Gᶜ.IsClique (sl.toFinset : Set V) := by
      rw [G.isClique_compl]
      intro x hx y hy hxy
      exact G.isIndepSet_neighborSet_of_triangleFree ht r (ha' x (List.mem_toFinset.mp hx)) (ha' y (List.mem_toFinset.mp hy)) hxy
    have em := contacts G sl base (by intro x hx y hy adj; exact G.isIndepSet_neighborSet_of_triangleFree ht r (ha' x hx) (ha' y hy) adj.ne adj)
    change encode G (sl++base)=shifted (contactsOf G base sl)++encode G base at em
    rw [← hu]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ok_contacts G A k hs sl base nodup sub indep,?_⟩
    rw [← em]
    exact degrees_bound G ht A k hs _ nodup sub
  exact ⟨by simp [cs,contactsOf,hd], hc, guard_, split⟩

private theorem grow_complete {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (k d : Nat) (ht : G.CliqueFree 3) (hs : Small G A k)
    (r : V) (front base : List V) (hn : (r::front++base).Nodup)
    (hall : (r::front++base).toFinset=A) (hd : front.length=d)
    (ha : ∀ x∈front,G.Adj r x) (hb : ∀ x∈base,¬G.Adj r x)
    (hcount : ∀ x∈front,d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k)
    (hmin : ∀ x∈A,d≤(A.filter (G.Adj x)).card)
    (horder : (contactsOf G base front).Pairwise (·≤·)) :
    encode G (r::front++base) ∈ grow k d (encode G base) := by
  obtain ⟨hcore_len, hcore_usable, hcore_guard, hcore_split⟩ :=
    extension_core G A k d ht hs r front base hn hall hd ha hb hcount hmin horder
  let cs := contactsOf G base front
  have split : encode G (r::front++base) = attach cs (encode G base) := hcore_split
  have hc : ∀ s ∈ cs, s ∈ usable k d (encode G base) := hcore_usable
  have guard_ : ∀ (u w : List Nat), cs=u++w → guardRows k (encode G base) (inds (encode G base)) u := hcore_guard
  have csl : cs.length=d := hcore_len
  have final_ : (degrees (attach cs (encode G base))).all (d≤·) = true := by
    rw [← split,degrees_encode,List.all_eq_true]
    intro n hh
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    simpa only [decide_eq_true_eq,sizeAt_finset G hn,hall] using hmin x (hall ▸ List.mem_toFinset.mpr hx)
  let base' := encode G base
  let tag (x : Nat) := (x,compat (inds base') x)
  let ts := cs.map tag
  have ret (ss : List Nat) : (ss.map tag).map Prod.fst = ss := by simp [tag,Function.comp_def]
  have tg (a) (ma : a∈ts) : a ∈ tagged k d base' := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ma
    exact List.mem_map.mpr ⟨x,hc x hx,rfl⟩
  have gg (u w : List (Nat × Nat)) (h : ts=u++w) : okContacts k (inds base') (u.reverse.map Prod.fst) := by
    let sl := cs.take u.length
    have split_ : cs=sl++cs.drop u.length := (List.take_append_drop u.length cs).symm
    have hu : sl.map tag=u := by
      change (cs.take u.length).map tag=u
      rw [List.map_take,show cs.map tag=u++w from h,List.take_left]
    have gh := Bool.and_eq_true_iff.mp (guard_ sl (cs.drop u.length) split_)
    rw [← hu,List.map_reverse,ret]
    simpa [okContacts] using gh.1
  have tslen : ts.length=d := by simp [ts,csl]
  have tsord : ts.Pairwise (fun a b => a.1 ≤ b.1) := List.pairwise_map.mpr horder
  rw [split]
  apply List.mem_map.mpr
  refine ⟨ts.reverse,?_,by simp [ts,ret]⟩
  have hk : 0<k := hs ∅ (by simp) (by simp)
  simpa only [List.append_nil,tslen,List.map_nil] using traverse_complete (tagged k d base') (inds base') k hk
    (fun u => (degrees (attach (u.reverse.map Prod.fst) base')).all (d≤·)) ts [] 0 tg
    (by intro a ha; obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha; rfl) (by simp) tsord
    (by simpa using gg) (by simpa only [List.append_nil,List.reverse_reverse,ts,ret,base'] using final_)

private def levels (norm : List Nat → List Nat) : Nat → Nat → Nat → List (List Nat)
  | 0,_,_ => []
  | k+1,n,cap => if n=0 then [[]] else
    ((List.range (min cap (min k (n-1)) + 1)).flatMap fun d =>
      (levels norm k (n-1-d) (k-1)).flatMap fun base => (grow (k+1) d base).map norm).eraseDups

private theorem sorted_neigh {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : Finset V) (base : List V) :
    ∃ l : List V, l.Nodup ∧ l.toFinset=N ∧ (contactsOf G base l).Pairwise (·≤·) := by
  let key (x : V) := bits (base.map fun y => decide (G.Adj x y))
  let ord (a b : V) := decide (key a ≤ key b)
  let l := N.toList.mergeSort ord
  have h := List.mergeSort_perm N.toList ord
  refine ⟨l,h.nodup_iff.mpr N.nodup_toList,?_,?_⟩
  · ext x
    simp [l]
  · have htr (a b c) : ord a b → ord b c → ord a c := by simp only [ord,decide_eq_true_eq]; omega
    have htot (a b) : ord a b || ord b a := by simp [ord,le_total]
    have sort_ := List.pairwise_mergeSort htr htot N.toList
    apply List.pairwise_map.mpr
    simpa only [ord,decide_eq_true_eq] using sort_

private theorem split_data {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (norm : List Nat → List Nat)
    (k : Nat) (A : Finset V) (non : A.Nonempty) (cap : Nat) (hs : Small G A (k+1))
    (hu : A.Nonempty → ∃ x∈A,(A.filter (G.Adj x)).card ≤ cap)
    (hrec : ∀ (B : Finset V), Small G B k →
      (B.Nonempty → ∃ x∈B,(B.filter (G.Adj x)).card ≤ k-1) →
      ∃ base : List V, base.Nodup ∧ base.toFinset=B ∧
        encode G base ∈ levels norm k B.card (k-1)) :
    ∃ (r : V) (front base : List V) (d : Nat),
      (r::front++base).Nodup ∧ (r::front++base).toFinset=A ∧ front.length=d ∧ d ≤ min cap (min k (A.card-1)) ∧
      (∀ x∈front, G.Adj r x) ∧ (∀ x∈base, ¬G.Adj r x) ∧
      (∀ x∈front, d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k+1) ∧
      (∀ x∈A, d≤(A.filter (G.Adj x)).card) ∧
      (contactsOf G base front).Pairwise (·≤·) ∧
      encode G base ∈ levels norm k (A.card-1-d) (k-1) := by
    obtain ⟨r,hr,hmin⟩ := A.exists_min_image (fun x => (A.filter (G.Adj x)).card) non
    let N := A.filter (G.Adj r)
    let B := A \ insert r N
    let d := N.card
    have hNr : r∉N := by simp [N]
    have hNA : N⊆A := Finset.filter_subset ..
    have hBA : B⊆A := Finset.sdiff_subset
    have hdk : d≤k := Nat.le_of_lt_succ (hs N hNA (neighbors_small G ht A r))
    have hBcard : B.card + d + 1 = A.card := by
      have hh := Finset.card_sdiff_add_card_eq_card (Finset.insert_subset hr hNA)
      rw [Finset.card_insert_of_notMem hNr] at hh
      omega
    have hu' : d ≤ min cap (min k (A.card-1)) := le_min (by obtain ⟨x,hx,hh⟩ := hu non; exact (hmin x hx).trans hh) (le_min hdk (Nat.le_sub_one_of_lt (by omega)))
    have rB : r∉B := by simp [B]
    have hbase (x) (hx : x∈B) : ¬G.Adj r x := by
      have h := Finset.mem_sdiff.mp hx
      exact fun ha => h.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h.1,ha⟩))
    have noK : Small G B k := by
      intro S hS hI
      have rn : r∉S := fun h => rB (hS h)
      have indep : Gᶜ.IsClique (insert r S : Finset V) := by
        rw [Finset.coe_insert,SimpleGraph.isClique_insert_of_notMem rn]
        exact ⟨hI,fun x hx => ⟨fun e => rn (e ▸ hx),hbase x (hS hx)⟩⟩
      have hh := hs (insert r S) (Finset.insert_subset hr (hS.trans hBA)) indep
      rw [Finset.card_insert_of_notMem rn] at hh
      omega
    obtain ⟨base,hbn,hb,cls⟩ := hrec B noK (by
      rintro ⟨x,hx⟩
      have mm := noK (B.filter (G.Adj x)) (Finset.filter_subset ..) (neighbors_small G ht B x)
      exact ⟨x,hx,by omega⟩)
    obtain ⟨front,hfn,hf,sorted_⟩ := sorted_neigh G N base
    have ha (x) (hx : x∈front) : G.Adj r x := (Finset.mem_filter.mp (hf ▸ List.mem_toFinset.mpr hx)).2
    have hnot (x) (hx : x∈base) := hbase x (hb ▸ List.mem_toFinset.mpr hx)
    have dl : front.length=d := by rw [← List.toFinset_card_of_nodup hfn,hf]
    have nodup : (r::front++base).Nodup := by
      apply List.nodup_cons.mpr
      constructor
      · change r ∉ front++base
        rw [List.mem_append,not_or]
        exact ⟨fun h => hNr (hf ▸ List.mem_toFinset.mpr h), fun h => rB (hb ▸ List.mem_toFinset.mpr h)⟩
      · exact List.nodup_append.mpr ⟨hfn,hbn,fun x hx y hy e => hnot y hy (e ▸ ha x hx)⟩
    have cover : (r::front++base).toFinset=A := by
      ext x
      simp only [List.toFinset_cons,List.toFinset_append,hf,hb,B,Finset.mem_insert,Finset.mem_union,Finset.mem_sdiff]
      have h1 : x=r → x∈A := fun h => h ▸ hr
      have h2 : x∈N → x∈A := fun h => hNA h
      grind
    have hcount (x) (hx : x∈front) : d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k+1 := by
      have xN : x∈N := hf ▸ List.mem_toFinset.mpr hx
      have adj := ha x hx
      have eq : A.filter (G.Adj x)=insert r (B.filter (G.Adj x)) := by
        ext y
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_sdiff,B]
        constructor
        · rintro ⟨yA,xy⟩
          by_cases yr : y=r
          · exact Or.inl yr
          · exact Or.inr ⟨⟨yA,not_or.mpr ⟨yr,fun yN => G.isIndepSet_neighborSet_of_triangleFree ht r adj (Finset.mem_filter.mp yN).2 xy.ne xy⟩⟩,xy⟩
        · rintro (rfl|⟨⟨yA,_⟩,xy⟩)
          · exact ⟨hr,adj.symm⟩
          · exact ⟨yA,xy⟩
      have mm := hmin x (hNA xN)
      have mx := hs (A.filter (G.Adj x)) (Finset.filter_subset ..) (neighbors_small G ht A x)
      have rn : r∉B.filter (G.Adj x) := fun h => rB (Finset.mem_filter.mp h).1
      rw [eq,Finset.card_insert_of_notMem rn] at mm mx
      rw [sizeAt_finset G hbn,hb]
      exact ⟨mm,mx⟩
    have hcls : encode G base ∈ levels norm k (A.card-1-d) (k-1) := by
      simpa only [show A.card-1-d=B.card by omega] using cls
    exact ⟨r, front, base, d, nodup, cover, dl, hu', ha, hnot, hcount, hmin, sorted_, hcls⟩

private theorem levels_complete {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (norm : List Nat → List Nat)
    (hnorm : ∀ l : List V, ∃ l' : List V, l'.Perm l ∧ encode G l'=norm (encode G l))
    (k : Nat) (A : Finset V) (cap : Nat) (hs : Small G A k)
    (hu : A.Nonempty → ∃ x∈A,(A.filter (G.Adj x)).card ≤ cap) :
    ∃ vs : List V, vs.Nodup ∧ vs.toFinset=A ∧ encode G vs ∈ levels norm k A.card cap := by
  induction k generalizing A cap with
  | zero => have h := hs ∅ (by simp) (by simp); simp at h
  | succ k ih =>
    by_cases empty : A=∅
    · subst A; exact ⟨[],by simp,by simp,by simp [encode,levels]⟩
    have non := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨r, front, base, d, nodup, cover, dl, hu', ha, hnot, hcount, hmin, sorted_, cls⟩ :=
      split_data G ht norm k A non cap hs hu (fun B noK huB => ih B (k-1) noK huB)
    have grown := grow_complete G A (k+1) d ht hs r front base nodup cover dl ha hnot hcount hmin sorted_
    obtain ⟨l,hperm,heq⟩ := hnorm (r::front++base)
    refine ⟨l,hperm.nodup_iff.mpr nodup,?_,?_⟩
    · rw [← cover]
      ext x
      exact List.mem_toFinset.trans (hperm.mem_iff.trans List.mem_toFinset.symm)
    · rw [heq,levels,if_neg (Finset.card_ne_zero.mpr non)]
      apply List.mem_eraseDups.mpr
      apply List.mem_flatMap.mpr
      refine ⟨d,List.mem_range.mpr (Nat.lt_succ_of_le hu'),List.mem_flatMap.mpr ⟨encode G base,?_,List.mem_map.mpr ⟨_,grown,rfl⟩⟩⟩
      exact cls


private def swapAt {α : Type*} : Nat → List α → List α
  | 0,x::y::xs => y::x::xs
  | i+1,x::xs => x::swapAt i xs
  | _,l => l

private theorem swap_perm {α : Type*} (i : Nat) (l : List α) : (swapAt i l).Perm l := by
  induction i generalizing l with
  | zero => cases l with | nil => rfl | cons a l => cases l with | nil => rfl | cons b l => exact List.Perm.swap a b l
  | succ i ih => cases l with | nil => rfl | cons a l => exact List.Perm.cons a (ih l)

private def exchange : Nat → Nat → Nat
  | 0,x => 4*(x/4)+2*(x%2)+((x/2)%2)
  | i+1,x => 2*exchange i (x/2)+x%2

private theorem bits_swap (i : Nat) (l : List Bool) (h : i+2≤l.length) :
    bits (swapAt i l)=exchange i (bits l) := by
  induction i generalizing l with
  | zero =>
    obtain ⟨a,b,l,rfl⟩ : ∃ a b t,l=a::b::t := by cases l with | nil => simp at h | cons a l => cases l with | nil => simp at h | cons b t => exact ⟨_,_,_,rfl⟩
    cases a <;> cases b <;> simp [swapAt,bits,exchange] <;> omega
  | succ i ih =>
    cases l with
    | nil => simp at h
    | cons a t =>
      have e := ih t (by simp at h; omega)
      cases a <;> simp [swapAt,bits,exchange,half_step,e]

private theorem swap_map {α β : Type*} (f : α→β) (i : Nat) (l : List α) :
    (swapAt i l).map f=swapAt i (l.map f) := by
  induction i generalizing l with
  | zero => cases l with | nil => rfl | cons a l => cases l <;> rfl
  | succ i ih => cases l with | nil => rfl | cons a l => simp [swapAt,ih]

private def swapCode : Nat → List Nat → List Nat
  | 0,p::q::rs => (p%2+2*q)::(p/2)::rs
  | i+1,p::rs => exchange i p :: swapCode i rs
  | _,l => l

private theorem swap_encode {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Nat) (l : List V) (h : i+2≤l.length) : encode G (swapAt i l) = swapCode i (encode G l) := by
  induction i generalizing l with
  | zero =>
    obtain ⟨a,b,t,rfl⟩ : ∃ a b t,l=a::b::t := by cases l with | nil => simp at h | cons a l => cases l with | nil => simp at h | cons b t => exact ⟨_,_,_,rfl⟩
    by_cases adj : G.Adj a b <;> simp [swapAt,swapCode,encode,bits,adj,G.adj_comm b a,Nat.add_comm]
    omega
  | succ i ih =>
    cases l with
    | nil => simp at h
    | cons a t =>
      have hi : i+2≤t.length := by simp at h; omega
      simp only [swapAt,encode,swap_map,swapCode,List.cons.injEq]
      exact ⟨bits_swap i _ (by simpa using hi),ih t hi⟩

private def relabel (swaps rows : List Nat) :=
  swaps.foldl (fun l i => if i+2≤l.length then swapCode i l else l) rows

private theorem relabel_real {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (swaps : List Nat) (l : List V) : ∃ l', l'.Perm l ∧ encode G l'=relabel swaps (encode G l) := by
  induction swaps generalizing l with
  | nil => exact ⟨l,.refl _,rfl⟩
  | cons i is ih =>
    by_cases hi : i+2≤l.length
    · obtain ⟨t,ht,he⟩ := ih (swapAt i l)
      exact ⟨t,ht.trans (swap_perm ..),by simpa [relabel,encode_length,hi,swap_encode G i l hi] using he⟩
    · simpa [relabel,encode_length,hi] using ih l


private def renumber : List Nat → List Nat
  | [1,2,1,0] => [2]
  | [1,2,3,2,2,1,0] => [2,4]
  | [1,4,3,2,2,1,0] => [3,2,5,4]
  | [1,8,3,2,2,1,0] => [4,3,2,3,5,4]
  | [1,9,3,2,2,1,0] => [2,4]
  | [1,12,3,2,2,1,0] => [5,4,3,2,4,3,5,4]
  | [1,16,3,2,2,1,0] => [5,4,3,2,4,3,5,4]
  | [1,17,3,2,2,1,0] => [3,2,5,4]
  | [1,18,3,2,2,1,0] => [4,3,2,3,5,4]
  | [3,2,2,3,2,1,0] => [5,4,3,2,1,0,5,4,3,2,1,5,4,3,2,5,4,3,4]
  | [3,2,4,3,2,1,0] => [5,4,3,2,1,0,4,3,2,1,5,4,3,2,5,4,3,4]
  | [3,2,6,3,2,1,0] => [5,4,3,2,1,0,4,3,2,1,5,4,3,2,4,3]
  | [3,2,10,1,1,1,0] => [4,3,2,1,0,5,4,3,2,1,5,4,3,2,4,3]
  | [3,4,8,3,2,1,0] => [4,3,2,1,0,3,2,1,5,4,3,2,5,4,3,4]
  | [3,4,9,1,1,1,0] => [2,1,0,2,1,3,2,5]
  | [3,4,9,3,2,1,0] => [4,3,2,1,0,3,2,1,5,4,3,2,4,3]
  | [3,4,9,3,2,2,1,0] => [3,5]
  | [3,8,8,3,2,1,0] => [3,2,1,0,3,2,1,5,4,3,2,5,4,3,4]
  | [3,8,9,1,1,1,0] => [5,4,3,2,1,0,2,1,5,4,3,2]
  | [3,8,9,3,2,1,0] => [3,2,1,0,3,2,1,5,4,3,2,4,3]
  | [3,8,17,3,2,2,1,0] => [4,3,6,5]
  | [3,10,8,1,1,1,0] => [3,2,1,0,3,2,1,4,3,2,3]
  | [3,10,10,1,1,1,0] => [2,1,0,3,2,1,2,4,3,5,4,5]
  | [3,12,8,3,2,1,0] => [2,1,0,3,2,1,4,3,2,3]
  | [3,12,9,1,0,1,0] => [1,5]
  | [3,12,17,3,2,2,1,0] => [4,6]
  | [3,16,9,1,1,1,0] => [0,5,4,3,2]
  | [3,16,18,3,2,2,1,0] => [5,4,3,4,6,5]
  | [3,18,10,1,1,1,0] => [1,5,4,3,5,4,5]
  | [3,18,18,3,2,2,1,0] => [3,5,4,6]
  | [3,24,16,3,2,2,1,0] => [1,6,5,4,3,5,4,6,5]
  | [3,24,17,3,2,2,1,0] => [6,5,4,3,5,4,6,5]
  | [3,24,18,3,2,2,1,0] => [6,5,4,3,6,5,4,6,5,6]
  | [7,24,66,137,3,12,9,3,2,2,1,0] => [0,4,3,2,5,4,3,5,4,8,7,10,9]
  | [7,24,130,145,3,12,9,3,2,2,1,0] => [0,5,4,3,2,5,4,3,5,4,9,8,7,8,10,9]
  | [7,24,146,145,3,12,9,3,2,2,1,0] => [5,7,9]
  | [7,24,194,129,3,2,6,3,2,2,1,0] => [2,8,10]
  | [7,24,194,129,3,12,9,3,2,2,1,0] => [0,5,4,3,2,5,4,3,5,4,5,10,9,8,7,9,8,10,9]
  | [7,24,194,137,3,2,6,3,2,2,1,0] => [2,8,10]
  | [7,24,194,137,3,12,9,3,2,2,1,0] => [7,6,5,4,3,2,1,0,9,8,7,6,5,4,3,2,1,8,7,6,5,4,3,2,7,6,5,4,3,9,8,7,6,5,4,10,9,8,7,6,5,7,6,8,7,9,8,10]
  | [7,24,194,145,3,12,9,3,2,2,1,0] => [6,5,4,3,2,1,0,8,7,6,5,4,3,2,1,8,7,6,5,4,3,2,8,7,6,5,4,3,9,8,7,6,5,4,10,9,8,7,6,5,7,6,8,7,9,8,10]
  | [7,36,132,146,3,2,6,3,2,2,1,0] => [4,6]
  | [7,36,140,146,3,2,6,3,2,2,1,0] => [4,6]
  | [7,36,196,130,3,2,6,3,2,2,1,0] => [2,4,6,8,10]
  | [7,36,196,134,3,2,6,3,2,2,1,0] => [2,4,6,8,10]
  | [7,36,196,146,3,2,6,3,2,2,1,0] => [4,6]
  | [7,260,140,144,3,2,6,3,2,2,1,0] => [2,1,9,8,7,6,5,4,10,9,8,7,6,5,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,260,140,145,3,2,6,3,2,2,1,0] => [4,3,2,1,0,6,5,4,3,2,1,3,2,5,4,3,6,5,4,8,7,6,5,8,7,6,10,9,8,7,9,8,10,9]
  | [7,260,140,146,3,2,6,3,2,2,1,0] => [3,2,1,0,1,4,3,2,5,4,3,4,9,8,7,6,8,10,9]
  | [7,260,268,145,3,2,6,3,2,2,1,0] => [9,8,7,6,5,4,3,2,1,0,1,10,9,8,7,6,5,4,3,2,9,8,7,6,5,4,3,5,4,6,8,10]
  | [7,260,268,145,3,12,9,3,2,2,1,0] => [5,7,9]
  | [7,264,146,144,3,2,6,3,2,2,1,0] => [2,1,9,8,7,6,5,4,10,9,8,7,6,5,9,8,7,6,10,9,8,7,10,9,8,10,9,10]
  | [7,264,146,145,3,2,6,3,2,2,1,0] => [4,3,2,1,0,1,4,3,2,6,5,4,3,4,9,8,7,6,8,10,9]
  | [7,264,146,146,3,2,6,3,2,2,1,0] => [3,2,1,0,5,4,3,2,1,3,2,5,4,3,6,5,4,8,7,6,5,8,7,6,10,9,8,7,9,8,10,9]
  | [7,264,274,146,3,2,6,3,2,2,1,0] => [9,8,7,6,5,4,3,2,1,0,1,10,9,8,7,6,5,4,3,2,9,8,7,6,5,4,3,5,4,7,6,9,8,10]
  | [7,280,146,144,3,2,6,3,2,2,1,0] => [2,1,2,9,8,7,6,5,4,10,9,8,7,6,5,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,280,146,146,3,2,6,3,2,2,1,0] => [1,4,6]
  | [7,280,194,129,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,3,2,1,0,3,2,1,10,9,8,7,6,5,4,3,2,10,9,8,7,6,5,4,3,5,4,6,8,10]
  | [7,280,194,144,3,2,6,3,2,2,1,0] => [2,1,2,9,8,7,6,5,4,10,9,8,7,6,5,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,280,194,145,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,3,2,1,0,3,2,1,10,9,8,7,6,5,4,3,2,10,9,8,7,6,5,4,3,5,4,6,8,10]
  | [7,280,194,146,3,2,6,3,2,2,1,0] => [2,1,9,8,7,6,5,4,10,9,8,7,6,5,9,8,7,6,10,9,8,7,10,9,8,10,9,10]
  | [7,280,274,146,3,2,6,3,2,2,1,0] => [1,2,4,6,8,10]
  | [7,292,196,130,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,3,2,1,0,3,2,1,10,9,8,7,6,5,4,3,2,10,9,8,7,6,5,4,3,5,4,7,6,9,8,10]
  | [7,292,196,134,3,2,6,3,2,2,1,0] => [4,6]
  | [7,292,196,144,3,2,6,3,2,2,1,0] => [2,1,2,9,8,7,6,5,4,10,9,8,7,6,5,9,8,7,6,10,9,8,7,10,9,8,10,9,10]
  | [7,292,196,145,3,2,6,3,2,2,1,0] => [2,1,9,8,7,6,5,4,10,9,8,7,6,5,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,292,196,146,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,3,2,1,0,3,2,1,10,9,8,7,6,5,4,3,2,10,9,8,7,6,5,4,3,5,4,7,6,9,8,10]
  | [7,292,268,145,3,2,6,3,2,2,1,0] => [1,2,8,10]
  | [7,292,268,145,3,12,9,3,2,2,1,0] => [5,7,9]
  | [7,384,258,134,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,384,258,134,3,12,9,3,2,2,1,0] => [0,8,7,6,5,4,3,2,9,8,7,6,5,4,3,10,9,8,7,6,5,4,8]
  | [7,384,260,137,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,10,9,8,7,10,9,8,10,9,10]
  | [7,384,260,145,3,12,9,3,2,2,1,0] => [0,8,7,6,5,4,3,2,9,8,7,6,5,4,3,10,9,8,7,6,5,4,7,10,9,8,10]
  | [7,384,264,137,3,12,9,3,2,2,1,0] => [0,9,8,7,6,5,4,3,2,9,8,7,6,5,4,3,10,9,8,7,6,5,4,8,7,9,8,10]
  | [7,384,268,137,3,2,6,3,2,2,1,0] => [2,10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,384,268,137,3,12,9,3,2,2,1,0] => [7,6,5,4,3,2,1,0,5,4,3,2,1,7,6,5,4,3,2,9,8,7,6,5,4,3,8,7,6,5,4,8,7,6,5,7,6,8,7,10,9,8,10]
  | [7,384,268,145,3,2,6,3,2,2,1,0] => [2,10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,384,268,145,3,12,9,3,2,2,1,0] => [6,5,4,3,2,1,0,6,5,4,3,2,1,7,6,5,4,3,2,8,7,6,5,4,3,8,7,6,5,4,8,7,6,5,7,6,8,7,10,9,8,10]
  | [7,384,274,146,3,2,6,3,2,2,1,0] => [2,10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,10,9,8,7,10,9,8,10,9,10]
  | [7,384,274,148,3,12,9,3,2,2,1,0] => [2,10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,9,8,7,10,9,8,10,9,10]
  | [7,384,276,145,3,12,9,3,2,2,1,0] => [10,9,8,7,6,5,4,9,8,7,6,5,10,9,8,7,6,10,9,8,7,10,9,8,9,10]
  | [7,388,258,134,3,2,6,3,2,2,1,0] => [4,3,2,1,0,6,5,4,3,2,1,4,3,2,5,4,3,6,5,4,7,6,5,8,7,6,9,8,7,8,10,9]
  | [7,388,260,137,3,2,6,3,2,2,1,0] => [4,3,2,1,0,2,1,4,3,2,6,5,4,3,5,4,10,9,8,7,6,9,8,10,9]
  | [7,388,260,145,3,12,9,3,2,2,1,0] => [1,10,9,8,7,6,5,4,9,8,7,6,5,10,9,8,7,6,10,9,8,7,10,9,8,9,10]
  | [7,388,264,137,3,12,9,3,2,2,1,0] => [1,10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,9,8,7,10,9,8,10,9,10]
  | [7,388,268,137,3,2,6,3,2,2,1,0] => [1,2,8,10]
  | [7,388,268,145,3,2,6,3,2,2,1,0] => [9,8,7,6,5,4,3,2,1,0,1,10,9,8,7,6,5,4,3,2,9,8,7,6,5,4,3,5,4,6,8,10]
  | [7,388,268,145,3,12,9,3,2,2,1,0] => [5,7,9]
  | [7,388,274,146,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,10,9,8,7,9,8,10,9]
  | [7,388,274,148,3,12,9,3,2,2,1,0] => [2,1,10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,9,8,7,10,9,8,10,9,10]
  | [7,388,276,145,3,12,9,3,2,2,1,0] => [1,10,9,8,7,6,5,4,9,8,7,6,5,10,9,8,7,6,10,9,8,7,10,9,8,9,10]
  | [7,392,258,134,3,2,6,3,2,2,1,0] => [3,2,1,0,2,1,4,3,2,5,4,3,5,4,10,9,8,7,6,9,8,10,9]
  | [7,392,260,137,3,2,6,3,2,2,1,0] => [3,2,1,0,5,4,3,2,1,4,3,2,5,4,3,6,5,4,7,6,5,8,7,6,9,8,7,8,10,9]
  | [7,392,268,137,3,2,6,3,2,2,1,0] => [2,1,2,4,6,8,10]
  | [7,392,268,145,3,2,6,3,2,2,1,0] => [10,9,8,7,6,5,4,10,9,8,7,6,5,10,9,8,7,6,10,9,8,7,10,9,8,10,9,10]
  | [7,392,274,146,3,2,6,3,2,2,1,0] => [9,8,7,6,5,4,3,2,1,0,1,10,9,8,7,6,5,4,3,2,9,8,7,6,5,4,3,5,4,7,6,9,8,10]
  | [15,304,164,162,82,3,2,9,1,1,1,0] => [2,1,0,10,9,8,7,6,5,4,3,2,1,9,8,7,6,5,4,3,2,6,5,4,3,6,5,7,6,8,7,9,10]
  | [15,304,196,138,73,1,6,3,2,2,1,0] => [2,1,3,2,8,10]
  | [15,584,392,268,145,3,2,6,3,2,2,1,0] => [5,7]
  | _ => []

private def normalized (g : List Nat) := relabel (renumber g) g

theorem degrees_length (g : List Nat) : (degrees g).length=g.length := by
  have step (xs : List Nat) (m : Nat) : (bump m xs).length=xs.length := by
    induction xs generalizing m with | nil => rfl | cons a xs ih => simp [bump,ih]
  induction g with | nil => rfl | cons a g ih => simp [degrees,step,ih]

theorem bump_sum (xs : List Nat) (m : Nat) : (bump m xs).sum=xs.sum+countBits xs.length m := by
  induction xs generalizing m with | nil => rfl | cons a xs ih => simp [bump,countBits,ih]; omega

def edges_ : List Nat → Nat
  | [] => 0
  | m::t => countBits t.length m + edges_ t

theorem energy (rows : List Nat) : (degrees rows).sum=2*edges_ rows := by
  induction rows with
  | nil => rfl
  | cons m t ih => simp [degrees,edges_,bump_sum,degrees_length,ih]; omega

theorem count_shift (n a j : Nat) : countBits (j+n) (2^j*a)=countBits n a := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : 2^(j+1)*a=2*(2^j*a) := by rw [pow_succ]; ring
    rw [Nat.succ_add,countBits,e]
    simp [ih]

theorem count_full (d n : Nat) : countBits (d+n) (2^d-1)=d := by
  induction d with
  | zero =>
    have h (t : Nat) : countBits t 0=0 := by induction t with | zero => rfl | succ k ih => simp [countBits,ih]
    simp [h]
  | succ d ih =>
    have hp : 0 < 2^d := Nat.two_pow_pos _
    have split : 2^(d+1)-1=2*(2^d-1)+1 := by rw [pow_succ]; omega
    rw [Nat.succ_add,countBits,split,half_step,ih]
    omega

theorem shifted_length (xs : List Nat) : (shifted xs).length=xs.length := by
  induction xs with | nil => rfl | cons a xs ih => simp [shifted,ih]

theorem edges_attached (xs b : List Nat) : edges_ (attach xs b) =
    xs.length + (xs.map (countBits b.length)).sum + edges_ b := by
  have h (ls : List Nat) : edges_ (shifted ls++b)=(ls.map (countBits b.length)).sum+edges_ b := by
    induction ls with
    | nil => simp [shifted]
    | cons a ls ih => simp [shifted,edges_,shifted_length,count_shift,ih,Nat.add_assoc]
  simp [attach,edges_,shifted_length,count_full,h,Nat.add_assoc]

def Extension (k d : Nat) (b cs : List Nat) : Prop :=
  cs.length = d ∧ (∀ x ∈ cs, x ∈ usable k d b) ∧ okContacts k (inds b) cs = true
private abbrev b4_0 := [7,24,130,145,3,2,6,3,2,2,1,0]
private abbrev b4_1 := [7,24,146,145,3,2,6,3,2,2,1,0]
private abbrev b4_2 := [7,24,194,145,3,2,6,3,2,2,1,0]
private abbrev b4_3 := [7,280,146,145,3,2,6,3,2,2,1,0]
private abbrev b4_4 := [7,280,194,137,3,2,6,3,2,2,1,0]
private abbrev b4_5 := [7,24,98,137,3,12,9,3,2,2,1,0]
private abbrev b4_6 := [7,132,268,137,3,12,9,3,2,2,1,0]
private abbrev b4_7 := [7,196,268,137,3,12,9,3,2,2,1,0]
private abbrev b4_8 := [7,388,258,134,3,12,9,3,2,2,1,0]
private abbrev b4_9 := [7,388,268,137,3,12,9,3,2,2,1,0]
private abbrev b4_10 := [15,296,196,140,73,1,6,3,2,2,1,0]
private abbrev b4_11 := [15,352,196,146,82,3,10,10,1,0,1,0]
private def roots4 : List (List Nat) := [b4_0,b4_1,b4_2,b4_3,b4_4,b4_5,b4_6,b4_7,b4_8,b4_9,b4_10,b4_11]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
private theorem smaller4 : (levels normalized 5 12 4).all (fun b => decide (b∈roots4)) = true := by decide +kernel



theorem bit_decode (xs ys : List Bool)
    (hlen : xs.length = ys.length) (he : bits xs = bits ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hlen.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases x <;> cases y <;> simp [bits] at he ⊢ <;> first | omega | exact ih _ hlen (by omega)

theorem row_decode {V : Type} (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (x y : V) (xs ys : List V) (hlen : xs.length = ys.length)
    (he : bits (xs.map fun z => decide (G.Adj x z)) =
      bits (ys.map fun z => decide (H.Adj y z))) (i : Nat)
    (ha : i < xs.length) (hb : i < ys.length) :
    G.Adj x xs[i] ↔ H.Adj y ys[i] := by
  have hd := bit_decode _ _ (by simpa using hlen) he
  have got := congrArg (fun l : List Bool => l[i]?) hd
  simpa [List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb] using got

theorem read_edge {V : Type} (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (xs ys : List V) (hlen : xs.length = ys.length) (he : encode G xs = encode H ys)
    (i j : Nat) (ha : i < xs.length) (hb : i < ys.length)
    (hc : j < xs.length) (hd : j < ys.length) :
    G.Adj xs[i] xs[j] ↔ H.Adj ys[i] ys[j] := by
  induction xs generalizing ys i j with
  | nil => simp at ha
  | cons x xs ih =>
    cases ys with
    | nil => simp at hb
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [encode, List.cons.injEq] at he
      cases i <;> cases j
      · simp
      · exact row_decode G H x y xs ys hlen he.1 _ (by simpa using hc) (by simpa using hd)
      · rw [G.adj_comm, H.adj_comm]
        exact row_decode G H x y xs ys hlen he.1 _ (by simpa using ha) (by simpa using hb)
      · exact ih ys hlen he.2 _ _ (by simpa using ha) (by simpa using hb)
          (by simpa using hc) (by simpa using hd)

def HasCode (D : SimpleGraph (Fin 15)) [DecidableRel D.Adj] (c : List Nat) :=
  ∃ xs : List (Fin 15), xs.Nodup ∧ xs.toFinset = Finset.univ ∧ encode D xs = c

theorem iso_code (G H : SimpleGraph (Fin 15))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : List Nat)
    (hg : HasCode G c) (hh : HasCode H c) : Nonempty (G ≃g H) := by
  obtain ⟨xs,nx,ux,ex⟩ := hg
  obtain ⟨ys,ny,uy,ey⟩ := hh
  have len : xs.length = ys.length := by
    rw [← List.toFinset_card_of_nodup nx,← List.toFinset_card_of_nodup ny,ux,uy]
  have bij (l : List (Fin 15)) (hn : l.Nodup) (hu : l.toFinset = Finset.univ) :
      Function.Bijective l.get := by
    refine ⟨List.nodup_iff_injective_get.mp hn, ?_⟩
    intro v
    exact List.mem_iff_get.mp (by simp [← List.mem_toFinset, hu])
  let a := Equiv.ofBijective xs.get (bij xs nx ux)
  let b := Equiv.ofBijective ys.get (bij ys ny uy)
  let p := finCongr len
  let e := a.symm.trans (p.trans b)
  refine ⟨⟨e,?_⟩⟩
  intro x y
  obtain ⟨i,rfl⟩ := a.surjective x
  obtain ⟨j,rfl⟩ := a.surjective y
  have edge := read_edge G H xs ys len (ex.trans ey.symm) i.val j.val
    i.isLt (by rw [←len];exact i.isLt) j.isLt (by rw [←len];exact j.isLt)
  change H.Adj (e (a i)) (e (a j)) ↔ G.Adj (a i) (a j)
  simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact edge.symm

def Cover15 :=
  ∃ A : Fin 1319 → SimpleGraph (Fin 15),
    ∀ (D : SimpleGraph (Fin 15)) [DecidableRel D.Adj],
      D.CliqueFree 3 → Dᶜ.CliqueFree 6 → D.edgeFinset.card = 30 → D.minDegree = 2 →
      ∃ i, Nonempty (A i ≃g D)

theorem finish_cover (L : List (List Nat)) (n : L.length = 1319)
    (cover : ∀ (D : SimpleGraph (Fin 15)) [DecidableRel D.Adj],
      D.CliqueFree 3 → Dᶜ.CliqueFree 6 → D.edgeFinset.card = 30 → D.minDegree = 2 →
        ∃ c ∈ L, HasCode D c) : Cover15 := by
  classical
  have chooseOne (c : List Nat) : ∃ G : SimpleGraph (Fin 15),
      ∀ D : SimpleGraph (Fin 15), ∀ [DecidableRel D.Adj], HasCode D c → Nonempty (G ≃g D) := by
    by_cases h : ∃ G : SimpleGraph (Fin 15), ∃ (_ : DecidableRel G.Adj), HasCode G c
    · obtain ⟨G,inst,hg⟩ := h
      exact ⟨G, fun D _ hd => iso_code G D c hg hd⟩
    exact ⟨⊥,fun D inst hd => False.elim (h ⟨D,inst,hd⟩)⟩
  choose f hf using chooseOne
  let p := finCongr n.symm
  refine ⟨fun i => f (L.get (p i)), ?_⟩
  intro D inst ht hs he hm
  obtain ⟨c,hc,hD⟩ := cover D ht hs he hm
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
  refine ⟨p.symm j, ?_⟩
  change Nonempty (f (L.get (p (p.symm j))) ≃g D)
  rw [p.apply_symm_apply]
  exact hf _ D hD



def tags (b : List Nat) : List (Nat × Nat × Nat) :=
  let J := (inds b).filter (fun p => p.2 == 4)
  (usable 6 2 b).map fun a => (a, countBits b.length a, compat J a)

def options (b : List Nat) (ts : List (Nat × Nat × Nat)) : List (Nat × Nat) :=
  ts.flatMap fun a =>
    (ts.filter fun c => a.1 ≤ c.1 && 2 + (a.2.1 + c.2.1) + edges_ b == 30 &&
      a.2.2 &&& c.2.2 == 0).map fun c => (a.1,c.1)

def pairCode (b : List Nat) (p : Nat × Nat) := attach [p.1,p.2] b

def expandSwaps : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, n => if n ≤ 1 then [] else n % 16 :: expandSwaps k (n / 16)

theorem options_of_two (b : List Nat) (a c : Nat)
    (ha : a ∈ usable 6 2 b) (hc : c ∈ usable 6 2 b) (ord : a ≤ c)
    (price : 2 + (countBits b.length a + countBits b.length c) + edges_ b = 30)
    (guarded : okContacts 6 (inds b) [a,c] = true) :
    (a,c) ∈ options b (tags b) := by
  let J := (inds b).filter (fun p => p.2 == 4)
  let T (x : Nat) := (x, countBits b.length x, compat J x)
  have tog : compat J a &&& compat J c = 0 := by
    apply (and_mask J (fun p => a &&& p.1 == 0) (fun p => c &&& p.1 == 0)).mpr
    intro p hp h1
    obtain ⟨hi,he⟩ := List.mem_filter.mp hp
    have he' : p.2 = 4 := beq_iff_eq.mp he
    have hh := List.all_eq_true.mp guarded p hi
    cases h2 : c &&& p.1 == 0 with
    | false => rfl
    | true => simp only [List.filter_cons,h1,h2,if_true,he'] at hh; contradiction
  apply List.mem_flatMap.mpr
  refine ⟨T a,List.mem_map.mpr ⟨a,ha,rfl⟩,List.mem_map.mpr ⟨T c,?_,rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c,hc,rfl⟩,by simp [T,ord,price,tog]⟩

theorem extract (G : SimpleGraph (Fin 15)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6) (he : G.edgeFinset.card = 30)
    (hm : G.minDegree = 2) :
    ∃ b ∈ roots4, ∃ p ∈ options b (tags b), HasCode G (pairCode b p) := by
  let U : Finset (Fin 15) := Finset.univ
  have bounded : Small G U 6 := by
    intro I _ hI
    by_contra! hc
    exact (hi.mono hc) I ⟨hI,rfl⟩
  have low : U.Nonempty → ∃ x∈U,(U.filter (G.Adj x)).card≤2 := by
    intro _
    obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
    refine ⟨v,Finset.mem_univ _,?_⟩
    simp only [U,← SimpleGraph.neighborFinset_eq_filter,SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hn (l : List (Fin 15)) := relabel_real G (renumber (encode G l)) l
  obtain ⟨r,front,base,d,nodup,cover,dl,hu,ha,hnot,hcount,hmin,sorted_,cls⟩ :=
    split_data G ht normalized 5 U (by simp [U]) 2 bounded low
      (fun B noK huB => levels_complete G ht normalized hn 5 B 4 noK huB)
  obtain ⟨cslen,hc,guarded,enc⟩ :=
    extension_core G U 6 d ht bounded r front base nodup cover dl ha hnot hcount hmin sorted_
  let vs := r :: front ++ base
  have dg : degrees (encode G vs) = vs.map (fun x => G.degree x) := by
    rw [degrees_encode]
    apply List.map_congr_left
    intro x _
    rw [sizeAt_finset G nodup,cover]
    simp only [U,← SimpleGraph.neighborFinset_eq_filter,SimpleGraph.card_neighborFinset_eq_degree]
  have de : d = 2 := by
    have dd := dg
    unfold vs at dd
    rw [enc] at dd
    simp only [attach,degrees,List.length_append,shifted_length,count_full,List.cons_append,
      List.map_cons,List.cons.injEq] at dd
    have hr := G.minDegree_le_degree r
    have hu' := le_trans hu (min_le_left _ _)
    omega
  rw [de] at cls cslen hc
  have hu15 : U.card = 15 := by simp [U]
  rw [hu15,show (15:Nat)-1-2=12 by rfl,show (5:Nat)-1=4 by rfl] at cls
  have hb : encode G base ∈ roots4 :=
    of_decide_eq_true (List.all_eq_true.mp smaller4 (encode G base) cls)
  have total : edges_ (encode G vs) = 30 := by
    have w := List.sum_toFinset (fun x => G.degree x) nodup
    rw [cover] at w
    have en := energy (encode G vs)
    rw [dg,← w] at en
    have tot := G.sum_degrees_eq_twice_card_edges
    change (∑ x, G.degree x) = _ at en
    omega
  have ok : okContacts 6 (inds (encode G base)) (contactsOf G base front) = true :=
    (Bool.and_eq_true_iff.mp (guarded _ [] (by simp))).1
  unfold vs at total
  rw [enc] at total
  generalize contactsOf G base front = cs at cslen hc ok enc sorted_ total
  obtain ⟨a,c,rfl⟩ : ∃ a c, cs = [a,c] := by
    cases cs with
    | nil => simp at cslen
    | cons a cs =>
      cases cs with
      | nil => simp at cslen
      | cons c cs =>
        simp at cslen
        exact ⟨a,c,by rw [cslen]⟩
  have hor : a ≤ c := (List.pairwise_cons.mp sorted_).1 c (by simp)
  rw [edges_attached] at total
  simp only [List.map_cons,List.length_cons,List.length_nil,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero] at total
  exact ⟨_,hb,(a,c),options_of_two _ _ _ (hc a (by simp)) (hc c (by simp)) hor total ok,
    vs,nodup,cover,enc⟩

theorem cover_of_lists (L : List (List Nat)) (len : L.length = 1319)
    (hall : ∀ b ∈ roots4, ∀ p ∈ options b (tags b), ∃ g ∈ L, ∃ s, relabel s (pairCode b p) = g) :
    Cover15 := by
  apply finish_cover L len
  intro G inst ht hi he hm
  obtain ⟨b,hb,p,hp,xs,nx,ux,ex⟩ := extract G ht hi he hm
  obtain ⟨g,hg,s,eq⟩ := hall b hb p hp
  obtain ⟨ys,hy,ey⟩ := relabel_real G s xs
  exact ⟨g,hg,ys,hy.nodup_iff.mpr nx,by rw [← ux];ext v;simp only [List.mem_toFinset,hy.mem_iff],by rw [ey,ex,eq]⟩



def applyWord (s : List Nat) (x : Nat) := s.foldl (fun a i => exchange i a) x

theorem swap_zero (i : Nat) : exchange i 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [exchange,ih]

theorem swap_three (i : Nat) : exchange (i+2) 3 = 3 := by
  simp [exchange,swap_zero]

theorem swap_double (i a : Nat) : exchange (i+1) (2*a) = 2*exchange i a := by
  simp [exchange]

theorem pair_explicit (b : List Nat) (a c : Nat) : pairCode b (a,c) = 3::(2*a)::c::b := by
  simp [pairCode,attach,shifted]

theorem swap_pair (b : List Nat) (a c i : Nat) :
    swapCode (i+3) (pairCode b (a,c)) =
      pairCode (swapCode i b) (exchange i a,exchange i c) := by
  simp only [pair_explicit,swapCode,swap_three,swap_double]

theorem swap_pres_len (b : List Nat) (i : Nat) : (swapCode i b).length = b.length := by
  induction i generalizing b with
  | zero =>
    cases b with
    | nil => rfl
    | cons a b => cases b <;> rfl
  | succ i ih =>
    cases b with
    | nil => rfl
    | cons a b => simp [swapCode,ih]

theorem lift_word (s : List Nat) (b : List Nat) (a c : Nat) (valid : ∀ i ∈ s, i+2 ≤ b.length) :
    relabel (s.map (·+3)) (pairCode b (a,c)) =
      pairCode (relabel s b) (applyWord s a, applyWord s c) := by
  induction s generalizing b a c with
  | nil => rfl
  | cons i s ih =>
    have hi := valid i (by simp)
    have hpc : (i+3)+2 ≤ (pairCode b (a,c)).length := by
      rw [pair_explicit]
      simp only [List.length_cons]
      omega
    have step := ih (swapCode i b) (exchange i a) (exchange i c) (by
      intro j hj
      rw [swap_pres_len]
      exact valid j (by simp [hj]))
    simp only [relabel,List.map_cons,List.foldl_cons,hpc,hi,if_true,swap_pair,applyWord]
    exact step

theorem flip_pair (b : List Nat) (a c : Nat) :
    relabel [1] (pairCode b (a,c)) = pairCode b (c,a) := by
  simp [pair_explicit,relabel,swapCode,exchange]

def goodWords (b : List Nat) (words : List (List Nat)) :=
  words.all fun s => s.all (fun i => i+2 ≤ b.length) && relabel s b == b

def rapid (b : List Nat) (words : List (List Nat)) (p : Nat × Nat) (k : Nat) :=
  if k < 128 then
    let s := words[k]?.getD []
    let x := applyWord s p.1
    let y := applyWord s p.2
    if x ≤ y then pairCode b (x,y) else pairCode b (y,x)
  else relabel (expandSwaps 60 (k-128)) (pairCode b p)

theorem rapid_sound (b : List Nat) (words : List (List Nat)) (h : goodWords b words = true)
    (p : Nat × Nat) (k : Nat) : ∃ s, relabel s (pairCode b p) = rapid b words p k := by
  obtain ⟨a,c⟩ := p
  unfold rapid
  by_cases hk : k < 128
  · rw [if_pos hk]
    let w := words[k]?.getD []
    have wh : (∀ i ∈ w, i+2 ≤ b.length) ∧ relabel w b = b := by
      unfold w
      cases e : words[k]? with
      | none => simp [relabel]
      | some s =>
        have hw := List.all_eq_true.mp h s (List.mem_of_getElem? e)
        simpa only [Option.getD_some,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
          beq_iff_eq] using hw
    have lift := lift_word w b a c wh.1
    rw [wh.2] at lift
    change ∃ s, relabel s (pairCode b (a,c)) =
      if applyWord w a ≤ applyWord w c then pairCode b (applyWord w a,applyWord w c)
      else pairCode b (applyWord w c,applyWord w a)
    split
    · exact ⟨_,lift⟩
    · refine ⟨w.map (·+3) ++ [1],?_⟩
      simp only [relabel,List.foldl_append]
      exact (congrArg (relabel [1]) lift).trans (flip_pair ..)
  · rw [if_neg hk]
    exact ⟨_,rfl⟩

def fastCheck (b : List Nat) (words : List (List Nat)) (target : List (List Nat)) :
    List (Nat × Nat) → List Nat → Bool
  | [], [] => true
  | p::ps, z::cs =>
    match target[z % 512]? with
    | none => false
    | some g => rapid b words p (z / 512) == g && fastCheck b words target ps cs
  | _,_ => false

theorem fastCheck_sound (b : List Nat) (words : List (List Nat)) (target : List (List Nat))
    (ps : List (Nat × Nat)) (cert : List Nat)
    (hw : goodWords b words = true) (ok : fastCheck b words target ps cert = true)
    (p : Nat × Nat) (hp : p ∈ ps) :
    ∃ g ∈ target, ∃ s, relabel s (pairCode b p) = g := by
  induction ps generalizing cert with
  | nil => simp at hp
  | cons q qs ih =>
    cases cert with
    | nil => simp [fastCheck] at ok
    | cons z zs =>
      cases e : target[z % 512]? with
      | none => simp [fastCheck,e] at ok
      | some g =>
        simp only [fastCheck,e,Bool.and_eq_true,beq_iff_eq] at ok
        rcases List.mem_cons.mp hp with hq|h
        · subst q
          obtain ⟨s,hs⟩ := rapid_sound b words hw p (z / 512)
          exact ⟨g,List.mem_of_getElem? e,s,hs.trans ok.1⟩
        · exact ih zs ok.2 h

/- For each of the twelve cores, tags records the usable independent
masks, their cardinalities and the bitsets of disjoint independent four-sets.
A witness for each admissible pair encodes the target index in nine low bits.
The quotient gives the index of a verified automorphism of the core,
or, from 128 on, an explicit word for the changes of root. Words have
a leading 1 and one base-sixteen digit per adjacent swap. Each word is
checked in Lean. Its effect on the contact rows is proved by lift_word. -/

set_option maxHeartbeats 3500000 in
def tags0 : List (Nat × Nat × Nat) :=
  [(2048,1,11638527911),(1024,1,7759346680),(512,1,14410279645),(1536,2,5543439064),(256,1,13857581007),(2304,2,9423669127),(768,2,13302850253),(128,1,4279672694),(2176,2,3038025510),(1152,2,3457555312),(64,1,16764632370),(2112,2,11361703202),(1088,2,7620933936),(192,2,3877018930),(2240,3,2769589538),(1216,3,3323337008),(32,1,16659774601),(2080,2,11286205569),(1056,2,7524464776),(544,2,13974071433),(1568,3,5375666312),(288,2,13438149769),(2336,3,9138455681),(800,3,12900196489),(96,2,16647191552),(2144,3,11277816832),(1120,3,7520270336),(16,1,536839167),(2064,2,364217255),(1040,2,243139576),(528,2,451609309),(1552,3,174719704),(272,2,435782607),(2320,3,296846215),(784,3,417923789)] ++
  [(144,2,521569142),(2192,3,353665830),(1168,3,236323696),(8,1,17176624248),(1032,2,7756200056),(520,2,14408116312),(1544,3,5541341272),(136,2,4278590576),(1160,3,3456505968),(72,2,16761388080),(1096,3,7617787952),(200,3,3875937328),(1224,4,3322288176),(40,2,16656530440),(1064,3,7521318920),(552,3,13971908616),(1576,4,5373569032),(104,3,16643947520),(1128,4,7517124608),(4,1,17175804935),(2052,2,11635119111),(516,2,14407526405),(260,2,13853910023),(2308,3,9420522503),(772,3,13300228101),(132,2,4278230022),(2180,3,3036713990),(68,2,16760568834),(2116,3,11358295042),(196,3,3875576834),(2244,4,2768278530),(36,2,16655711233),(2084,3,11282797569),(548,3,13971318785),(292,3,13434479617)] ++
  [(2340,4,9135309825),(804,4,12897574913),(100,3,16643128320),(2148,4,11274408960),(12,2,17175706624),(524,3,14407460864),(140,3,4278197248),(76,3,16760470528),(204,4,3875544064),(44,3,16655612928),(556,4,13971253248),(108,4,16643030016),(2,1,17175675903),(2050,2,11635000231),(1026,2,7755269112),(514,2,14407434973),(1538,3,5540676312),(258,2,13853787087),(2306,3,9420407687),(770,3,13300138701),(130,2,4278190966),(2178,3,3036676902),(1154,3,3456107376),(18,2,532677631),(2066,3,360711079),(1042,3,239076344),(530,3,448791261),(1554,4,171967192),(274,3,432014287),(2322,4,293602183),(786,4,415236813),(146,3,520094582),(2194,4,352322342),(1170,4,234881904),(10,2,17175675000)] ++
  [(1034,3,7755268216),(522,3,14407434328),(1546,4,5540675672),(138,3,4278190192),(1162,4,3456106608),(6,2,17175674887),(2054,3,11634999303),(518,3,14407434245),(262,3,13853786119),(2310,4,9420406791),(774,4,13300137989),(134,3,4278190086),(2182,4,3036676102),(14,3,17175674880),(526,4,14407434240),(142,4,4278190080),(1,1,4194303),(2049,2,3528615),(1025,2,4078584),(513,2,2845405),(1537,3,2763480),(257,2,3794895),(2305,3,3262343),(769,3,2712269),(129,2,1482614),(2177,3,1349414),(1153,3,1448816),(65,2,4193586),(2113,3,3527970),(1089,3,4077872),(193,3,1482034),(2241,4,1348898),(1217,4,1448240),(33,2,4193417),(2081,3,3527809)] ++
  [(1057,3,4077704),(545,3,2844809),(1569,4,2762888),(289,3,3794057),(2337,4,3261569),(801,4,2711689),(97,3,4193280),(2145,4,3527680),(1121,4,4077568),(17,2,4162559),(2065,3,3507111),(1041,3,4064248),(529,3,2818781),(1553,4,2753240),(273,3,3769295),(2321,4,3244935),(785,4,2687693),(145,3,1475446),(2193,4,1344294),(1169,4,1442672)]

set_option maxHeartbeats 3500000 in
def reps0 : List (Nat × Nat) :=
  [(108,785),(108,786),(108,1169),(108,1553),(108,1554),(142,785),(142,801),(142,804),(142,1121),(142,1169),(142,1217),(142,1553),(142,1569),(142,2145),(142,2193),(142,2241),(142,2337),(204,774),(204,785),(204,804),(526,1169),(526,1217),(526,1569),(526,2145),(526,2193),(526,2241),(526,2337),(556,2182),(556,2193),(1569,2182)]

def codes0 := reps0.map (pairCode b4_0)

def dest0 := codes0

set_option maxHeartbeats 3500000 in
def seqs0 : List (Nat) :=
  [183559584616133608532478995598074060814787544431085755374892073637804186,682292870324364119561316135610512179357021847108909110266189432,545697269063767231869956797623213459713,8731156305020199626613845709986639909428,9025817421399053997743206143746216650633,1848860225483121472,36970835466550612430684864427805440149173334,1]

def words0 := seqs0.map (expandSwaps 60)

set_option maxHeartbeats 3500000 in
def cert0 : List (Nat) :=
  [2,0,3,516,1025,520,9,10,5,1542,2059,12,13,14,15,2051,16,2579,17,2578,1541,19,2053,2577,2048] ++
  [514,521,1549,1559,3098,3094,3092,3096,1039,3093,1049,2065,1550,3603,3072,3601,3077,1029,1024,3602,529,531,522,1552,1562] ++
  [3611,533,1038,2052,3089,3612,1048,3588,2560,3585,2563,2562,3587,2561,3584,2564,3586,528,2069,2588,2058,1563,538,2584,1537] ++
  [1536,3075,3076,3074,1540,1538,1539,1551,1546,7,1561,1560,2063,1558,1557,2580,525,2068,21,1555,1543,2057,22,535,24] ++
  [2585,2050,26,2072,1553,2062,27,2076,2581,1028,4,526,536,3100,3099,2586,2576,1034,1045,2075,527,3609,3605,3606,3610] ++
  [3079,3607,2573,1033,1026,3091,3608,3604,3591,3599,3594,3596,3600,3590,3597,3592,3595,1027,3589,3598,3593,2074,2064,539,524] ++
  [2070,2587,1548,2060,3613,534,1051,515,3083,1544,3085,3088,3084,3081,3086,3082,3087,2067,1545,2055,2582,2567,2574,2565,2571] ++
  [2569,2575,2570,2566,2572,1030,1037,1040,1032,1036,1031,512,517,1043,1041,519,1047,1050,2061,1046]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem tags_ok0 : tags b4_0 = tags0 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem good0 : goodWords b4_0 words0 = true := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 50000 in
theorem ok0 : fastCheck b4_0 words0 dest0 (options b4_0 tags0) cert0 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
def tags1 : List (Nat × Nat × Nat) :=
  [(2048,1,727414231),(1024,1,484937464),(512,1,900520621),(1536,2,346327720),(256,1,866023911),(2304,2,588935623),(768,2,831281317),(128,1,267626494),(2176,2,189998550),(1152,2,216237816),(64,1,1047789402),(2112,2,710112594),(1088,2,476286552),(192,2,242460506),(2240,3,173221202),(1216,3,207849048),(32,1,1041235713),(2080,2,705393921),(1056,2,470257152),(544,2,873257473),(1568,3,335841792),(288,2,839809281),(2336,3,571109633),(800,3,806115329),(96,2,1040449280),(2144,3,704869632),(1120,3,469995008),(16,1,33546495),(2064,2,22765783),(1040,2,15171832),(528,2,28098733),(1552,3,10780840),(272,2,27156711),(2320,3,18505927),(784,3,25968805)] ++
  [(144,2,32743678),(2192,3,22225110),(1168,3,14909688),(8,1,1073585976),(1032,2,484806200),(520,2,900504104),(1544,3,346327592),(136,2,267487032),(1160,3,216106552),(72,2,1047633688),(1096,3,476155416),(200,3,242321176),(1224,4,207717912),(40,2,1041080064),(1064,3,470126080),(552,3,873241088),(1576,4,335841792),(104,3,1040293632),(1128,4,469863936),(4,1,1073512199),(2052,2,727217415),(516,2,900487685),(260,2,865892615),(2308,3,588804359),(772,3,831281157),(68,2,1047559938),(2116,3,709915906),(36,2,1041006337),(2084,3,705197313),(548,3,873224705),(292,3,839678209),(2340,4,570978561),(804,4,806115329),(100,3,1040219904),(2148,4,704673024)] ++
  [(12,2,1073487616),(524,3,900471296),(76,3,1047535360),(44,3,1040981760),(556,4,873208320),(108,4,1040195328),(2,1,1073479935),(2050,2,727187671),(1026,2,484704504),(514,2,900464813),(1538,3,346292392),(258,2,865861863),(2306,3,588775623),(770,3,831258789),(130,2,267387134),(2178,3,189792470),(1154,3,216006904),(18,2,33292543),(2066,3,22544599),(1042,3,14942456),(530,3,28049581),(1554,4,10748072),(274,3,27001063),(2322,4,18350279),(786,4,25952421),(146,3,32506110),(2194,4,22020310),(1170,4,14680312),(10,2,1073479736),(1034,3,484704312),(522,3,900464680),(1546,4,346292264),(138,3,267386936),(1162,4,216006712),(6,2,1073479687)] ++
  [(2054,3,727187463),(518,3,900464645),(262,3,865861639),(2310,4,588775431),(774,4,831258629),(14,3,1073479680),(526,4,900464640),(1,1,262143),(2049,2,226775),(1025,2,233208),(513,2,55981),(1537,3,35496),(257,2,162279),(2305,3,160199),(769,3,22693),(129,2,239614),(2177,3,206294),(1153,3,231160),(65,2,261978),(2113,3,226642),(1089,3,233048),(193,3,239450),(2241,4,206162),(1217,4,231000),(33,2,261889),(2081,3,226561),(1057,3,232960),(545,3,55809),(1569,4,35328),(289,3,162049),(2337,4,160001),(801,4,22529),(97,3,261888),(2145,4,226560),(1121,4,232960)] ++
  [(17,2,254207),(2065,3,221399),(1041,3,229624),(529,3,49325),(1553,4,32936),(273,3,155879),(2321,4,155847),(785,4,16549),(145,3,237822),(2193,4,205014),(1169,4,229624)]

set_option maxHeartbeats 3500000 in
def reps1 : List (Nat × Nat) :=
  [(14,785),(14,801),(14,1121),(14,1169),(14,1217),(14,1553),(14,1569),(14,2145),(14,2193),(14,2241),(14,2321),(14,2337),(44,785),(44,1169),(44,1170),(44,1553),(44,2193),(44,2194),(44,2321),(76,785),(76,786),(76,1169),(76,1553),(76,2193),(76,2321),(97,526),(97,774),(97,786),(97,1162),(97,1170),(97,1546),(97,1554),(97,2194),(97,2310),(97,2322)] ++
  [(100,786),(100,1169),(100,1170),(100,1553),(100,1554),(100,2194),(100,2322),(104,785),(104,786),(104,1170),(104,1554),(104,2194),(104,2321),(104,2322),(108,145),(108,146),(108,273),(108,274),(108,529),(108,530),(108,784),(108,1041),(108,1042),(108,1168),(108,1552),(108,2065),(108,2066),(108,2192),(108,2320),(138,801),(138,804),(138,1121),(138,1569),(138,2145),(138,2321)] ++
  [(138,2337),(145,526),(145,556),(145,801),(145,804),(146,556),(146,801),(146,804),(146,1121),(146,1128),(146,1569),(146,1576),(146,2145),(146,2148),(146,2337),(146,2340),(193,526),(193,774),(193,785),(193,786),(193,801),(193,804),(262,1121),(262,1169),(262,1217),(262,1553),(262,1569),(262,2145),(273,526),(273,556),(273,1128),(273,1569),(273,1576),(274,1121),(274,1128)] ++
  [(274,1569),(274,2145),(274,2148),(289,526),(289,1162),(289,1170),(289,1546),(289,1553),(289,1554),(289,2194),(292,1162),(292,1169),(292,1170),(292,1217),(292,1553),(292,2194),(518,1121),(518,1169),(518,1217),(518,1553),(518,1569),(518,2145),(518,2241),(522,801),(522,1121),(522,1569),(522,2145),(522,2193),(522,2241),(522,2321),(522,2337),(526,529),(526,545),(526,769),(526,1041)] ++
  [(526,1057),(526,1089),(526,1153),(526,1537),(526,2065),(526,2081),(526,2305),(529,556),(530,1121),(530,1128),(530,1569),(530,2145),(530,2148),(545,1162),(545,1170),(545,1546),(545,1554),(545,2193),(545,2194),(548,1169),(548,1170),(548,1553),(548,2193),(548,2194),(552,785),(552,1170),(552,2193),(552,2194),(552,2321),(556,1041),(556,2065),(556,2178),(770,1121),(770,1569),(770,2145)] ++
  [(774,1041),(774,1057),(785,1057),(785,1064),(786,1057),(786,1120),(786,2144),(800,1162),(800,1169),(800,1170),(800,1553),(800,2194),(801,1034),(801,1042),(801,1154),(801,1538),(801,2178),(804,1154),(804,2178),(1034,1121),(1034,1569),(1034,2145),(1034,2310),(1034,2322),(1034,2337),(1034,2340),(1042,1121),(1042,1128),(1042,1569),(1042,2145),(1042,2148),(1042,2310),(1042,2337),(1042,2340),(1057,1162)] ++
  [(1057,1170),(1057,1546),(1057,1554),(1057,2194),(1057,2310),(1057,2322),(1057,2340),(1064,1170),(1064,2194),(1064,2310),(1064,2322),(1064,2337),(1064,2340),(1121,1154),(1121,1538),(1121,2054),(1121,2066),(1121,2178),(1121,2306),(1128,2066),(1154,1569),(1154,2145),(1154,2310),(1154,2337),(1154,2340),(1162,2081),(1162,2306),(1170,2081),(1538,1569),(1538,2145),(1538,2310),(1538,2337),(1546,2054),(1546,2066),(1546,2178)] ++
  [(1546,2306),(1554,2054),(1569,2054),(1569,2066)]

def codes1 := reps1.map (pairCode b4_1)

def dest1 := codes1

set_option maxHeartbeats 3500000 in
def seqs1 : List (Nat) :=
  [682292870324364119561316135610512179357021847108909110266189432,1]

def words1 := seqs1.map (expandSwaps 60)

set_option maxHeartbeats 3500000 in
def cert1 : List (Nat) :=
  [14,17,210,209,215,214,213,140,212,211,179,176,56,698,696,694,139,169,697,175,695,198,197,217,221] ++
  [220,219,222,218,110,109,114,108,113,111,51,100,98,99,101,102,117,115,120,29,28,34,33,32,25] ++
  [31,30,27,26,37,41,40,39,35,44,48,46,45,43,21,24,23,22,20,19,57,52,50,61,54] ++
  [734,732,730,729,731,733,180,679,677,141,680,676,678,2,201,194,103,92,78,66,223,226,225,228,227] ++
  [148,121,129,224,172,557,560,555,558,556,559,554,202,104,79,229,741,149,49,71,72,73,74,232,675] ++
  [672,142,673,674,671,58,632,629,627,630,631,628,3,13,93,116,36,705,704,122,159,183,551,553,547] ++
  [552,549,550,548,86,90,89,88,87,91,532,534,536,531,535,533,529,526,527,530,524,528,525,4,94] ++
  [118,683,123,682,681,571,575,567,574,570,573,569,566,564,562,572,568,565,563,561,237,235,752,145,750] ++
  [753,751,60,144,170,685,686,684,246,746,744,742,745,743,236,245,714,720,717,718,715,719,716,713,661] ++
  [664,146,662,663,660,11,207,199,84,70,233,758,135,241,63,616,619,617,618,615,10,18,693,692,47] ++
  [69,134,168,691,593,591,597,589,595,587,592,596,588,594,590,206,216,208,200,85,234,749,712,710,709] ++
  [707,711,708,706,181,645,642,647,640,643,641,646,644,7,204,196,106,97,82,68,231,757,756,755,754] ++
  [151,126,131,239,174,577,579,582,576,580,578,581,205,107,83,748,152,747,244,639,635,637,638,633,636] ++
  [634,62,606,608,609,604,607,605,8,16,157,162,132,166,688,687,521,516,518,523,513,519,514,517,522] ++
  [512,520,515,9,655,658,650,127,654,133,653,657,652,649,656,651,648,154,153,158,137,156,155,53,136] ++
  [147,160,163,165,167,603,601,599,598,602,600,75,171,240,728,724,727,725,722,723,721,726,668,670,666] ++
  [667,665,143,669,6,203,195,105,96,80,67,230,248,247,760,759,150,125,130,238,173,59,625,626,622] ++
  [623,621,620,624,5,15,112,95,119,38,702,703,701,700,699,124,161,185,543,546,539,544,541,542,540] ++
  [545,538,537,243,242,81,736,740,739,735,738,737,184,182,186,659,138,1,188,187,76,64,189,191,128] ++
  [190,55,614,612,611,610,613,0,12,177,178,42,690,164,689,586,584,583,585,77,65,192,193]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem tags_ok1 : tags b4_1 = tags1 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem good1 : goodWords b4_1 words1 = true := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 50000 in
theorem ok1 : fastCheck b4_1 words1 dest1 (options b4_1 tags1) cert1 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
def tags2 : List (Nat × Nat × Nat) :=
  [(2048,1,727348679),(1024,1,484937464),(512,1,900717309),(1536,2,346524408),(256,1,866089455),(2304,2,588935623),(768,2,831477997),(128,1,267429814),(2176,2,189801862),(1152,2,216041136),(64,1,1047789330),(2112,2,710046978),(1088,2,476286480),(192,2,242263826),(2240,3,173024514),(1216,3,207652368),(32,1,1041235785),(2080,2,705328449),(1056,2,470257224),(544,2,873454153),(1568,3,336038472),(288,2,839874889),(2336,3,571109697),(800,3,806312009),(96,2,1040449280),(2144,3,704804096),(1120,3,469995008),(16,1,33546495),(2064,2,22700231),(1040,2,15171832),(528,2,28295421),(1552,3,10977528),(272,2,27222255),(2320,3,18505927),(784,3,26165485)] ++
  [(144,2,32546998),(2192,3,22028422),(1168,3,14713008),(8,1,1073585976),(1032,2,484806200),(520,2,900569656),(1544,3,346393144),(136,2,267421488),(1160,3,216041008),(72,2,1047633680),(1096,3,476155408),(200,3,242255632),(1224,4,207652368),(40,2,1041080072),(1064,3,470126088),(552,3,873306632),(1576,4,335907336),(104,3,1040293632),(1128,4,469863936),(4,1,1073512199),(2052,2,727217415),(260,2,865892615),(2308,3,588804359),(132,2,267396870),(2180,3,189801734),(68,2,1047559938),(2116,3,709915906),(196,3,242231042),(2244,4,173024514),(36,2,1041006337),(2084,3,705197313),(292,3,839678209),(2340,4,570978561),(100,3,1040219904),(2148,4,704673024)] ++
  [(12,2,1073487616),(140,3,267388672),(76,3,1047535360),(204,4,242222848),(44,3,1040981760),(108,4,1040195328),(2,1,1073479935),(2050,2,727187655),(1026,2,484704504),(514,2,900464893),(1538,3,346292472),(258,2,865861871),(2306,3,588775623),(770,3,831258861),(130,2,267387062),(2178,3,189792390),(1154,3,216006832),(18,2,33292543),(2066,3,22544583),(1042,3,14942456),(530,3,28049661),(1554,4,10748152),(274,3,27001071),(2322,4,18350279),(786,4,25952493),(146,3,32506038),(2194,4,22020230),(1170,4,14680240),(10,2,1073479736),(1034,3,484704312),(522,3,900464696),(1546,4,346292280),(138,3,267386928),(1162,4,216006704),(6,2,1073479687)] ++
  [(2054,3,727187463),(262,3,865861639),(2310,4,588775431),(134,3,267386886),(2182,4,189792262),(14,3,1073479680),(142,4,267386880),(1,1,262143),(2049,2,161223),(1025,2,233208),(513,2,252669),(1537,3,232184),(257,2,227823),(2305,3,160199),(769,3,219373),(129,2,42934),(2177,3,9606),(1153,3,34480),(65,2,261906),(2113,3,161026),(1089,3,232976),(193,3,42770),(2241,4,9474),(1217,4,34320),(33,2,261961),(2081,3,161089),(1057,3,233032),(545,3,252489),(1569,4,232008),(289,3,227657),(2337,4,160065),(801,4,219209),(97,3,261888),(2145,4,161024),(1121,4,232960)] ++
  [(17,2,254207),(2065,3,155847),(1041,3,229624),(529,3,246013),(1553,4,229624),(273,3,221423),(2321,4,155847),(785,4,213229),(145,3,41142),(2193,4,8326),(1169,4,32944)]

set_option maxHeartbeats 3500000 in
def reps2 : List (Nat × Nat) :=
  [(14,785),(14,801),(14,1121),(14,1169),(14,1217),(14,1553),(14,1569),(44,785),(44,1169),(44,1170),(44,1553),(76,785),(76,786),(76,1169),(76,1553),(97,142),(97,786),(97,1162),(97,1170),(97,1546),(97,1554),(100,786),(100,1169),(100,1170),(100,1553),(100,1554),(100,2194),(100,2322),(108,145),(108,273),(108,1041),(108,1042),(108,1168),(108,1552),(134,801)] ++
  [(134,1121),(134,1169),(134,1217),(134,1553),(134,1569),(134,2145),(134,2337),(140,785),(140,801),(140,1169),(140,1553),(142,145),(142,193),(142,273),(142,1041),(142,1057),(142,1089),(142,1153),(142,1537),(145,204),(196,785),(196,1169),(196,1553),(204,1041),(262,1121),(262,1169),(262,1217),(262,1224),(262,1553),(262,1569),(262,2145),(1034,1121),(1034,2145),(1034,2193),(1034,2241)] ++
  [(1034,2310),(1034,2321),(1034,2322),(1034,2337),(1034,2340),(1041,2148),(1041,2182),(1041,2241),(1041,2244),(1041,2310),(1041,2340),(1042,1121),(1042,1128),(1042,2145),(1042,2148),(1042,2241),(1042,2310),(1042,2340),(1057,1162),(1057,1170),(1057,2182),(1057,2193),(1057,2194),(1057,2310),(1057,2340),(1064,1170),(1064,2193),(1064,2194),(1064,2310),(1064,2321),(1064,2322),(1064,2337),(1064,2340),(1089,2182),(1089,2193)] ++
  [(1089,2194),(1089,2310),(1089,2322),(1089,2340),(1096,2193),(1096,2310),(1096,2321),(1096,2322),(1096,2337),(1096,2340),(1121,2308),(1128,2305),(1128,2308),(1153,2182),(1153,2310),(1160,2193),(1160,2310),(1160,2321),(1160,2337),(1160,2340),(1162,2308),(1169,2308),(1224,2308),(1544,2310)]

def codes2 := reps2.map (pairCode b4_2)

def dest2 := codes2

set_option maxHeartbeats 3500000 in
def seqs2 : List (Nat) :=
  [7646157338501756197684683517660163617878,36970835466550612430684864427805440149173334,6786,1]

def words2 := seqs2.map (expandSwaps 60)

set_option maxHeartbeats 3500000 in
def cert2 : List (Nat) :=
  [79,75,80,76,78,77,71,70,72,67,74,73,68,69,5,517,514,2,6,518,515,3,516,4,594] ++
  [593,86,82,84,83,81,87,85,111,110,112,114,113,109,14,526,525,13,106,107,108,104,103,105,1151] ++
  [128,1141,629,627,1664,1149,638,637,1139,639,1150,1660,628,1657,1659,1658,1656,1650,1648,1646,1649,1647,1645,541,560] ++
  [1081,1079,1080,583,623,1663,611,634,1102,1638,1636,1633,1631,1634,1637,1635,1632,575,571,577,576,572,574,573,591] ++
  [582,598,622,618,640,1148,1138,1126,610,605,1111,1098,633,631,1132,1118,1104,1051,1049,1045,1047,1050,1048,1046,584] ++
  [624,619,1653,612,1108,1652,1099,29,48,1593,1591,1592,1119,63,65,59,64,60,62,61,1561,1563,1557,1562,1559] ++
  [1560,1558,1579,1581,1069,1578,1068,1580,1548,1550,1038,1547,1037,1549,0,11,7,42,1082,1594,567,55,1033,1545,1546] ++
  [1034,1543,1032,1544,1569,1057,12,1056,1568,1055,1567,533,21,16,1054,1566,1053,1565,1564,99,98,100,102,101,96] ++
  [97,10,522,520,8,521,9,600,93,94,91,88,90,92,1106,1105,1618,1623,1620,1622,1621,1619,1617,539,536] ++
  [537,534,535,538,587,596,117,116,1136,1124,1096,1131,24,25,27,22,26,23,542,30,543,31,33,545,544] ++
  [32,19,20,531,532,17,529,15,530,18,578,66,579,595,115,1121,1129,1116,1610,1608,1606,1605,1609,1603,1602] ++
  [1607,1604,1086,1085,1088,1083,1089,1087,1084,592,586,599,626,620,1152,1145,1134,1122,614,606,1110,1094,636,1143,1130] ++
  [1117,1103,1061,1065,1063,1058,1059,1064,1062,1060,585,625,1661,613,635,1142,1127,1114,1100,1090,1598,1597,1600,1601,1595] ++
  [1599,1596,1573,1575,1577,1570,1576,1571,1574,1572,1028,1540,1542,1030,1537,1026,1538,1541,1029,1536,1027,1539,1,1589,1077] ++
  [43,1076,1588,1075,1587,1583,1074,1586,546,34,1073,1585,1072,1584,1582,122,121,1140,124,123,120,45,557,556,44] ++
  [119,1655,1654,118,1644,1643,1641,1642,1639,1640,28,46,54,580,621,616,126,608,603,1109,1093,632,1101,1113,1112] ++
  [1630,1628,1625,1624,1629,1626,1627,550,547,552,553,551,548,549,588,615,125,1147,1137,1125,602,1097,630,38,40] ++
  [35,39,41,36,37,561,49,563,51,53,565,562,50,564,52,1556,1044,1552,1042,1554,1555,1553,1043,1041,1551] ++
  [607,601,617,1651,95,609,604,89,1107,1091,1614,1616,1611,1615,1612,1613,569,568,590,127,1146,1135,1123,1095,57] ++
  [56,570,58,1590,47,589,581,597,1662,1144,1133,1120,1092,1128,1115]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem tags_ok2 : tags b4_2 = tags2 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem good2 : goodWords b4_2 words2 = true := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 50000 in
theorem ok2 : fastCheck b4_2 words2 dest2 (options b4_2 tags2) cert2 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
def tags3 : List (Nat × Nat × Nat) :=
  [(2048,1,45462231),(1024,1,30310392),(512,1,56282541),(1536,2,21646760),(256,1,54125799),(2304,2,36806855),(768,2,51954853),(128,1,16727038),(2176,2,11875030),(1152,2,13515768),(64,1,65486682),(2112,2,44380754),(1088,2,29769560),(192,2,15154010),(2240,3,10826322),(1216,3,12991320),(32,1,65076993),(2080,2,44085761),(1056,2,29392640),(544,2,54578433),(1568,3,20991232),(288,2,52487169),(2336,3,35692545),(800,3,50381825),(96,2,65027840),(2144,3,44052992),(1120,3,29376256),(16,1,2095359),(2064,2,1421527),(1040,2,948472),(528,2,1755309),(1552,3,673960),(272,2,1695975),(2320,3,1155271),(784,3,1622181)] ++
  [(144,2,2046206),(2192,3,1388758),(1168,3,932088),(8,1,67100472),(1032,2,30302008),(520,2,56282408),(1544,3,21646632),(136,2,16718648),(1160,3,13507384),(72,2,65478424),(1096,3,29761304),(200,3,15145752),(1224,4,12983064),(40,2,65068800),(1064,3,29384448),(552,3,54578432),(1576,4,20991232),(104,3,65019648),(1128,4,29368064),(4,1,67094279),(2052,2,45449735),(516,2,56280325),(260,2,54117383),(2308,3,36798471),(772,3,51954693),(68,2,65472258),(2116,3,44368386),(36,2,65062657),(2084,3,44073473),(548,3,54576385),(292,3,52478977),(2340,4,35684353),(804,4,50381825),(100,3,65013504),(2148,4,44040704)] ++
  [(12,2,67094272),(524,3,56280320),(76,3,65472256),(44,3,65062656),(556,4,54576384),(108,4,65013504),(2,1,67092735),(2050,2,45449431),(514,2,56279213),(258,2,54116583),(2306,3,36798663),(770,3,51953829),(130,2,16711934),(2178,3,11862230),(18,2,2081023),(2066,3,1409239),(530,3,1753261),(274,3,1687783),(2322,4,1147079),(786,4,1622181),(146,3,2031870),(2194,4,1376470),(10,2,67092536),(522,3,56279080),(138,3,16711736),(6,2,67092487),(2054,3,45449223),(518,3,56279045),(262,3,54116359),(2310,4,36798471),(774,4,51953669),(14,3,67092480),(526,4,56279040),(1,1,16383),(2049,2,13015)] ++
  [(1025,2,16376),(513,2,3501),(1537,3,3496),(257,2,9447),(2305,3,8391),(769,3,1189),(129,2,15358),(2177,3,13014),(1153,3,15352),(65,2,16218),(2113,3,12882),(1089,3,16216),(193,3,15194),(2241,4,12882),(1217,4,15192),(33,2,16129),(2081,3,12801),(1057,3,16128),(545,3,3329),(1569,4,3328),(289,3,9217),(2337,4,8193),(801,4,1025),(97,3,16128),(2145,4,12800),(1121,4,16128),(17,2,14591),(2065,3,12503),(1041,3,14584),(529,3,2221),(1553,4,2216),(273,3,8423),(2321,4,8391),(785,4,165),(145,3,14590)] ++
  [(2193,4,12502),(1169,4,14584)]

set_option maxHeartbeats 3500000 in
def reps3 : List (Nat × Nat) :=
  [(6,1121),(6,1169),(6,1217),(6,1553),(6,1569),(6,2145),(10,801),(10,1121),(10,1569),(10,2145),(10,2321),(10,2337),(12,785),(12,1169),(12,1553),(12,2193),(12,2321),(12,2337),(14,97),(14,145),(14,193),(14,273),(14,289),(14,529),(14,545),(14,769),(14,1041),(14,1057),(14,1089),(14,1153),(14,1537),(14,2065),(14,2081),(14,2113),(14,2177)] ++
  [(14,2305),(17,108),(17,526),(17,556),(17,2148),(33,526),(40,785),(40,2194),(40,2321),(40,2337),(44,145),(44,273),(44,529),(44,1041),(44,1168),(44,2065),(44,2192),(44,2305),(65,526),(65,774),(65,785),(65,786),(65,2340),(68,785),(68,786),(68,1169),(68,1553),(68,2337),(72,785),(72,786),(72,2321),(72,2337),(76,273),(76,529),(76,784)] ++
  [(76,1041),(76,2065),(76,2305),(96,785),(96,786),(96,2194),(96,2322),(97,138),(97,262),(97,274),(97,518),(97,522),(97,530),(97,770),(97,784),(97,2054),(97,2066),(97,2178),(97,2306),(97,2308),(100,273),(100,274),(100,529),(100,530),(100,784),(100,1041),(100,1552),(100,2065),(100,2066),(100,2192),(100,2305),(100,2320),(104,273),(104,274),(104,530)] ++
  [(104,784),(104,2066),(104,2305),(104,2320),(108,272),(108,528),(108,2064),(136,801),(136,804),(138,289),(138,545),(138,800),(192,774),(192,785),(192,786),(192,801),(192,804),(193,292),(193,518),(193,769),(193,770),(193,772),(193,784),(193,800),(200,273),(200,289),(200,769),(200,770),(200,772),(200,784),(200,800),(200,2305),(257,526),(257,1224),(257,2148)] ++
  [(258,1121),(258,1224),(258,1569),(260,1217),(260,1224),(260,1553),(260,2145),(262,1089),(262,1216),(262,1537),(273,524),(273,552),(273,1096),(273,1568),(289,522),(289,1552),(513,526),(513,2145),(513,2148),(513,2241),(514,1121),(514,1569),(514,2145),(514,2241),(516,1553),(516,2145),(516,2241),(518,1089),(518,1537),(518,2113),(518,2240),(520,2145),(520,2193),(520,2241),(520,2321)] ++
  [(520,2337),(522,545),(522,2065),(522,2081),(522,2113),(522,2177),(522,2240),(522,2305),(524,529),(524,2065),(524,2081),(524,2113),(524,2177),(524,2240),(524,2305),(526,2049),(528,2145),(528,2148),(528,2241),(529,2113),(529,2116),(529,2144),(529,2240),(530,1120),(530,2113),(530,2116),(530,2144),(530,2240),(544,2145),(544,2193),(544,2241),(545,2113),(545,2116),(545,2144),(545,2177)] ++
  [(545,2240),(548,2113),(548,2177),(548,2240),(552,2113),(552,2177),(552,2240),(552,2305),(768,1217),(768,1224),(768,2145),(768,2241),(769,1216),(769,2113),(769,2116),(769,2144),(769,2240),(770,1089),(770,1216),(770,2113),(770,2240),(772,1216),(772,2113),(772,2240),(784,1089),(784,1096),(784,1120),(784,1216),(784,2113),(784,2116),(784,2144),(784,2240),(785,1088),(785,2112),(786,1088)] ++
  [(786,2112),(800,1216),(800,2113),(800,2240),(801,2112),(1536,2145),(1536,2148),(1536,2241),(1537,2113),(1537,2116),(1537,2144),(1537,2240),(1544,2113),(1544,2116),(1544,2240),(1552,2113),(1552,2116),(1568,2113)]

def codes3 := reps3.map (pairCode b4_3)

def dest3 := codes3

set_option maxHeartbeats 3500000 in
def seqs3 : List (Nat) :=
  [31018412964952916565692980,1]

def words3 := seqs3.map (expandSwaps 60)

set_option maxHeartbeats 3500000 in
def cert3 : List (Nat) :=
  [243,763,245,764,249,762,731,733,730,732,63,64,242,244,633,631,629,632,630,235,156,55,54,53,56] ++
  [190,717,715,716,257,223,253,232,186,238,260,194,229,179,169,199,247,214,774,206,211,138,137,139,760] ++
  [758,189,72,136,182,217,107,759,100,588,586,587,585,234,227,167,164,58,61,59,704,705,703,258,224] ++
  [254,239,773,195,200,772,207,144,143,145,146,753,749,752,748,747,751,750,746,89,12,16,14,15,17] ++
  [69,68,118,117,119,120,121,685,687,683,686,684,771,226,256,233,188,241,770,197,230,181,170,202,248] ++
  [216,769,210,213,625,112,624,113,131,133,134,132,135,576,578,577,575,222,231,237,228,246,647,646,645] ++
  [644,648,643,642,641,219,554,556,555,553,124,126,127,125,123,128,728,187,180,729,727,726,209,212,221] ++
  [173,252,159,166,193,163,205,620,617,618,616,615,29,619,614,218,678,677,676,111,656,655,658,657,109] ++
  [745,743,108,744,101,571,574,573,570,572,37,39,38,36,183,725,184,71,177,724,723,97,152,150,67] ++
  [129,151,102,153,90,174,65,608,613,606,611,70,610,605,603,26,612,609,607,604,602,48,529,526,528] ++
  [524,527,525,700,701,699,698,697,696,99,695,581,584,583,582,580,579,49,563,561,19,564,562,560,559] ++
  [558,557,172,204,623,60,622,621,13,161,675,673,674,672,653,654,142,652,742,740,741,739,88,10,9] ++
  [6,11,8,7,2,3,1,5,4,0,168,714,713,710,712,711,85,149,147,148,78,757,756,33,25] ++
  [35,30,28,20,34,23,31,21,24,18,32,22,520,523,518,521,519,522,693,694,692,691,690,87,688] ++
  [689,628,116,115,77,627,626,514,516,517,512,515,513,682,680,106,681,679,86,98,660,661,103,659,79] ++
  [91,76,542,547,537,546,541,545,540,532,544,539,536,534,530,543,538,535,533,531,702,75,73,74,670] ++
  [668,671,669,768,225,767,240,766,196,201,765,208,650,651,649,738,734,737,736,735,41,43,42,44,105] ++
  [104,569,568,566,565,567,236,198,640,639,638,634,637,635,636,40,552,176,84,83,81,80,82,722,720] ++
  [185,719,178,721,718,220,171,250,157,165,191,162,203,667,130,155,154,666,175,66,761,62,596,601,600] ++
  [595,599,598,594,591,27,593,589,597,592,590,160,551,550,548,549,94,96,92,93,709,708,707,706,251] ++
  [158,192,665,664,122,663,662,755,754,57,52,47,50,46,51,110]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem tags_ok3 : tags b4_3 = tags3 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem good3 : goodWords b4_3 words3 = true := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 50000 in
theorem ok3 : fastCheck b4_3 words3 dest3 (options b4_3 tags3) cert3 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
def tags4 : List (Nat × Nat × Nat) :=
  [(2048,1,90917575),(1024,1,60620794),(512,1,112588284),(1536,2,43316728),(256,1,108242093),(2304,2,73597061),(768,2,103916716),(128,1,33446903),(2176,2,23743175),(1152,2,27024370),(64,1,130973523),(2112,2,88754755),(1088,2,59539282),(192,2,30301011),(2240,3,21645891),(1216,3,25975634),(32,1,130154248),(2080,2,88164864),(1056,2,58785544),(544,2,109180168),(1568,3,42005768),(288,2,104965128),(2336,3,71368704),(800,3,100770824),(96,2,130055936),(2144,3,88099328),(1120,3,58752768),(16,1,4192511),(2064,2,2836679),(1040,2,1898746),(528,2,3535100),(1552,3,1372408),(272,2,3383469),(2320,3,2293893),(784,3,3252396)] ++
  [(144,2,4086007),(2192,3,2771143),(1168,3,1857778),(8,1,134199096),(1032,2,60602168),(520,2,112571704),(1544,3,43300152),(264,2,108241960),(776,3,103916584),(72,2,130955024),(1096,3,59520784),(40,2,130135816),(1064,3,58767112),(552,3,109163784),(1576,4,41989384),(296,3,104965128),(808,4,100770824),(104,3,130037504),(1128,4,58734336),(4,1,134188807),(2052,2,90900999),(260,2,108233733),(2308,3,73596933),(132,2,33426183),(2180,3,23726599),(68,2,130944771),(2116,3,88738307),(196,3,30280451),(2244,4,21629443),(36,2,130125568),(2084,3,88148480),(292,3,104956928),(2340,4,71368704),(100,3,130027264),(2148,4,88082944)] ++
  [(12,2,134186752),(268,3,108233728),(76,3,130942720),(44,3,130123520),(300,4,104956928),(108,4,130025216),(2,1,134185215),(2050,2,90898631),(514,2,112558332),(258,2,108232877),(2306,3,73597061),(770,3,103907500),(130,2,33423607),(2178,3,23724231),(18,2,4161791),(2066,3,2818247),(530,3,3506428),(274,3,3375277),(2322,4,2293893),(786,4,3244204),(146,3,4063479),(2194,4,2752711),(10,2,134185016),(522,3,112558136),(266,3,108232744),(778,4,103907368),(6,2,134184967),(2054,3,90898439),(262,3,108232709),(2310,4,73596933),(134,3,33423367),(2182,4,23724039),(14,3,134184960),(270,4,108232704),(1,1,32767)] ++
  [(2049,2,19143),(1025,2,32762),(513,2,30204),(1537,3,30200),(257,2,9389),(2305,3,133),(769,3,9388),(129,2,23543),(2177,3,19143),(1153,3,23538),(65,2,32595),(2113,3,19011),(1089,3,32594),(193,3,23379),(2241,4,19011),(1217,4,23378),(33,2,32520),(2081,3,18944),(1057,3,32520),(545,3,29960),(1569,4,29960),(289,3,9224),(2337,4,0),(801,4,9224),(97,3,32512),(2145,4,18944),(1121,4,32512),(17,2,30975),(2065,3,18631),(1041,3,30970),(529,3,28924),(1553,4,28920),(273,3,8365),(2321,4,133),(785,4,8364)] ++
  [(145,3,22775),(2193,4,18631),(1169,4,22770)]

set_option maxHeartbeats 3500000 in
def reps4 : List (Nat × Nat) :=
  [(6,801),(6,1121),(6,1553),(6,1569),(6,2145),(6,2337),(10,1121),(10,2145),(10,2193),(10,2241),(10,2321),(10,2337),(12,785),(12,1169),(12,1553),(12,2193),(12,2321),(12,2337),(14,97),(14,145),(14,193),(14,273),(14,289),(14,529),(14,545),(14,769),(14,1041),(14,1057),(14,1089),(14,1153),(14,1537),(14,2065),(14,2081),(14,2113),(14,2177)] ++
  [(14,2305),(17,108),(17,270),(17,300),(17,2337),(17,2340),(33,270),(33,2182),(33,2194),(33,2310),(33,2321),(33,2322),(33,2337),(33,2340),(36,785),(36,1553),(36,2194),(36,2321),(36,2337),(40,2193),(40,2194),(40,2321),(40,2337),(44,145),(44,273),(44,529),(44,1041),(44,1168),(44,2065),(44,2192),(44,2305),(65,270),(65,778),(65,786),(65,2337)] ++
  [(65,2340),(68,785),(68,786),(68,2337),(72,786),(72,2193),(72,2321),(72,2337),(76,145),(76,273),(76,529),(76,784),(76,1041),(76,2065),(76,2305),(97,134),(97,262),(97,266),(97,522),(97,770),(97,2054),(97,2066),(97,2178),(97,2305),(97,2306),(97,2308),(97,2320),(97,2336),(100,273),(100,529),(100,2066),(100,2305),(100,2320),(104,2066),(104,2192)] ++
  [(104,2305),(104,2320),(129,270),(129,300),(129,801),(129,808),(129,2337),(129,2340),(134,289),(134,545),(134,1057),(134,2081),(145,268),(145,289),(145,292),(145,296),(145,2336),(193,266),(193,268),(193,289),(193,292),(193,296),(193,769),(193,2336),(257,270),(257,2145),(257,2148),(257,2337),(262,289),(262,545),(262,1057),(262,1089),(262,1153),(262,2081),(266,2081)] ++
  [(266,2113),(266,2177),(266,2305),(273,292),(273,2081),(273,2084),(273,2336),(289,2081),(289,2113),(289,2177),(289,2305),(289,2306),(289,2320),(292,2113),(292,2177),(296,2177)]

def codes4 := reps4.map (pairCode b4_4)

def dest4 := codes4

set_option maxHeartbeats 3500000 in
def seqs4 : List (Nat) :=
  [7578200557248757949886017227146105616538,39033162259730182170340506605779272996673562341498111335,9050186254830541159707611550711512306228,1]

def words4 := seqs4.map (expandSwaps 60)

set_option maxHeartbeats 3500000 in
def cert4 : List (Nat) :=
  [14,16,12,15,13,17,559,548,550,549,551,552,569,519,518,523,565,516,515,513,517,512,527,526,525] ++
  [529,528,524,544,536,530,539,534,1153,1156,130,1133,1132,1131,1134,1135,1136,1092,1090,1091,1093,1094,1148,1149,603] ++
  [615,612,1151,1150,1146,1147,117,1152,1065,1070,1067,1071,1069,1072,1068,1066,575,543,1110,1109,1113,1111,1121,1118,1116] ++
  [1120,1117,1119,1062,1060,1061,1063,1064,1167,1170,1142,1143,602,1144,1141,1145,69,76,75,77,1096,1095,1097,84,83] ++
  [82,80,79,78,1073,1075,1077,1076,572,535,1122,611,1126,1125,1025,1024,1027,1029,1028,1157,1137,600,10,9,8] ++
  [11,7,6,2,3,5,0,4,1,30,35,25,33,28,31,26,23,21,34,29,20,19,32,27,24] ++
  [22,18,620,619,623,624,621,622,570,531,630,632,631,633,90,1610,1613,1612,1611,628,626,597,627,625,88] ++
  [1591,1593,1592,1590,142,140,1161,604,141,122,139,87,576,136,616,137,138,135,134,133,86,555,567,563,129] ++
  [66,37,107,41,546,1159,1139,661,1691,653,666,151,94,566,520,44,1642,1640,1639,1106,1085,1050,1641,89,554] ++
  [67,39,578,581,582,580,579,587,589,588,586,1608,1609,584,1607,595,592,590,594,591,596,593,1587,1589,1586] ++
  [1588,1585,144,545,1158,1138,660,1690,652,1689,152,96,106,102,81,1638,1123,1636,1104,1084,1047,1637,1635,1634,1553] ++
  [1550,1552,1548,1551,1549,532,636,638,634,637,640,91,103,100,639,1617,1620,1619,1618,1616,1615,1614,1600,1598,1054] ++
  [1601,1599,1597,1596,1595,1594,521,46,68,74,72,1074,1026,111,109,1098,1101,1100,1099,1079,1081,1080,1078,573,538] ++
  [1130,1128,1129,1030,1033,1035,1031,1034,1032,1037,1036,1038,1041,1040,1039,127,124,1103,1102,1105,1108,542,1083,1082,1086] ++
  [1088,1089,562,514,1044,1046,1042,1045,1043,1053,1052,1051,1049,1048,1059,1058,1057,1056,1545,1547,1543,1542,1546,1544,574] ++
  [116,115,114,113,85,541,1678,1677,1676,649,1675,92,42,1539,1541,1536,1540,1537,1538,118,540,64,1673,1672,1674] ++
  [1671,1670,1669,104,1112,62,1652,1651,1650,1649,1566,1571,1561,1570,1565,1569,1564,1556,1568,1563,1560,1558,1554,1567,1562] ++
  [1559,1557,1555,43,55,51,45,47,56,54,57,50,52,49,53,65,63,61,60,59,58,642,1667,1665,641] ++
  [1668,1666,659,571,533,656,657,610,145,655,658,1646,1648,1644,1643,1647,1645,1175,651,599,1606,1604,1603,1602,1605] ++
  [1176,650,646,598,647,645,1664,1115,1124,629,1662,1661,1659,1127,1658,1663,1660,553,1584,1582,1579,1580,1578,1577,1583] ++
  [1581,150,148,609,149,1166,147,1173,1178,606,155,1165,126,120,663,1172,153,608,618,614,143,154,1164,125,119] ++
  [664,558,38,108,577,547,1171,1168,1688,1162,1140,605,617,613,146,1687,1163,128,121,1686,1685,654,1684,1683,97] ++
  [557,568,522,564,1154,70,40,112,48,1633,1632,1631,1630,1625,1628,1627,1107,1087,1055,1624,1623,1626,1622,1621,1629] ++
  [560,556,110,1576,1574,1572,1573,1575,93,105,601,101,99,98,36,537,1682,1169,1681,1679,1680,561,1155,1657,1114] ++
  [1656,1655,1653,1654]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem tags_ok4 : tags b4_4 = tags4 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem good4 : goodWords b4_4 words4 = true := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 50000 in
theorem ok4 : fastCheck b4_4 words4 dest4 (options b4_4 tags4) cert4 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
def tags5 : List (Nat × Nat × Nat) :=
  [(2048,1,44752245),(1024,1,30880683),(512,1,56485566),(1536,2,22356650),(256,1,54324862),(2304,2,36228212),(768,2,52225598),(128,1,15964665),(2176,2,10656113),(1152,2,13832617),(64,1,65863638),(2112,2,44621140),(576,2,55371414),(320,2,53276246),(2368,3,36228180),(832,3,51176982),(32,1,65273793),(2080,2,44227905),(1056,2,29569921),(160,2,14916033),(2208,3,10656065),(1184,3,12784001),(96,2,65077184),(2144,3,44096832),(16,1,2095167),(2064,2,710709),(1040,2,1519659),(528,2,1957950),(1552,3,1384490),(272,2,1894462),(2320,3,575540),(784,3,1892414),(144,2,1284153),(2192,3,170033),(1168,3,1249321)] ++
  [(8,1,67069902),(1032,2,30876554),(520,2,56452750),(1544,3,22356618),(264,2,54289998),(776,3,52192782),(72,2,65824710),(584,3,55338630),(328,3,53241414),(840,4,51144198),(40,2,65234880),(1064,3,29565824),(104,3,65038272),(4,1,67051457),(2052,2,44703041),(1028,2,30872449),(132,2,15931841),(2180,3,10623297),(1156,3,13832577),(68,2,65806272),(2116,3,44571968),(36,2,65216449),(2084,3,44178753),(1060,3,29561729),(164,3,14883265),(2212,4,10623297),(1188,4,12784001),(100,3,65019840),(2148,4,44047680),(12,2,67045312),(1036,3,30868352),(76,3,65800128),(44,3,65210304),(1068,4,29557632),(108,4,65013696)] ++
  [(2,1,67043391),(2050,2,44695605),(1026,2,30867499),(514,2,56426558),(1538,3,22347818),(258,2,54263870),(2306,3,36175924),(770,3,52166718),(130,2,15925305),(2178,3,10616881),(1154,3,13828137),(18,2,2031679),(2066,3,655413),(1042,3,1507371),(530,3,1900606),(1554,4,1376298),(274,3,1835070),(2322,4,524340),(786,4,1835070),(146,3,1245241),(2194,4,131121),(1170,4,1245225),(10,2,67043342),(1034,3,30867466),(522,3,56426510),(1546,4,22347786),(266,3,54263822),(778,4,52166670),(6,2,67043329),(2054,3,44695553),(1030,3,30867457),(134,3,15925249),(2182,4,10616833),(1158,4,13828097),(14,3,67043328)] ++
  [(1038,4,30867456),(1,1,65535),(2049,2,56693),(1025,2,13227),(513,2,59070),(1537,3,8874),(257,2,61054),(2305,3,52340),(769,3,58942),(129,2,39417),(2177,3,39281),(1153,3,4521),(65,2,65494),(2113,3,56660),(577,3,59030),(321,3,61014),(2369,4,52308),(833,4,58902),(33,2,65473),(2081,3,56641),(1057,3,13185),(161,3,39361),(2209,4,39233),(1185,4,4481),(97,3,65472),(2145,4,56640),(17,2,63551),(2065,3,55349),(1041,3,12331),(529,3,57406),(1553,4,8234),(273,3,59454),(2321,4,51252),(785,4,57406),(145,3,38969)] ++
  [(2193,4,38961),(1169,4,4137)]

set_option maxHeartbeats 3500000 in
def reps5 : List (Nat × Nat) :=
  [(6,785),(6,833),(6,1553),(6,2145),(6,2321),(6,2369),(10,1185),(10,2145),(10,2193),(10,2209),(12,785),(12,1169),(12,1553),(12,2193),(12,2321),(14,97),(14,145),(14,161),(14,273),(14,321),(14,529),(14,577),(14,769),(14,1041),(14,1057),(14,1153),(14,1537),(14,2065),(14,2081),(14,2113),(14,2177),(14,2305),(17,108),(17,1038),(17,1068)] ++
  [(36,785),(36,1553),(40,786),(40,1169),(40,2193),(40,2322),(44,145),(44,273),(44,274),(44,529),(44,784),(44,1041),(44,2065),(44,2320),(72,1169),(72,1170),(76,145),(76,146),(76,273),(76,529),(76,1041),(76,1168),(76,2065),(76,2192),(108,144),(108,272),(108,1040),(129,1038),(132,785),(132,833),(132,1553),(132,2322),(134,273),(134,321),(134,529)] ++
  [(134,577),(134,769),(134,1537),(134,2113),(134,2305),(134,2320),(145,1036),(145,1064),(164,274),(164,769),(164,784),(257,1038),(257,1158),(257,1185),(257,1188),(257,2182),(258,1185),(258,1188),(258,2145),(258,2209),(266,1057),(266,1184),(266,2081),(266,2177),(273,1030),(273,1036),(273,1060),(273,1156),(273,1184),(273,2054),(274,1057),(274,1060),(274,1184),(274,2081),(274,2084)] ++
  [(274,2144),(274,2180),(321,1030),(321,1153),(321,1154),(321,2054),(769,1030),(769,2054),(1025,1038),(1026,2145),(1030,1537),(1030,2113),(1030,2305),(1030,2306),(1034,1057),(1034,2065),(1034,2113),(1057,2306)]

def codes5 := reps5.map (pairCode b4_5)

def dest5 := codes5

set_option maxHeartbeats 3500000 in
def seqs5 : List (Nat) :=
  [183611733507870146111662625658449657534469749342579758332508117161900186,43234591892277942964717819662720446665211869468882189124299787691913,29155635045184,1]

def words5 := seqs5.map (expandSwaps 60)

set_option maxHeartbeats 3500000 in
def cert5 : List (Nat) :=
  [0,1,2,3,4,5,35,547,36,548,545,549,551,552,550,522,525,526,524,523,556,553,555,554,559] ++
  [558,83,86,88,89,60,1089,1087,1088,1090,532,581,100,103,1038,1036,1034,1035,1037,574,63,64,65,66,529] ++
  [67,68,69,70,71,72,73,74,575,576,578,577,78,590,79,591,571,528,6,7,9,8,10,11,12] ++
  [14,13,527,18,19,17,16,20,21,22,24,23,25,26,28,27,29,31,30,37,38,40,39,42,43] ++
  [41,44,46,47,1073,1586,1074,1585,53,51,52,54,55,57,566,564,563,565,569,567,32,544,1576,1573,1575] ++
  [1574,533,582,90,92,93,1080,1082,1079,1081,1077,1078,1075,1076,597,593,595,594,572,1602,1600,1601,1599,530,579] ++
  [611,606,1062,1063,1064,1061,1060,1059,1572,1571,534,583,624,623,557,1616,45,1103,1614,1615,1102,512,1072,1069,1070] ++
  [1071,1066,1068,1065,1067,1548,1550,1546,1549,1547,531,580,622,619,621,620,1594,1592,1588,1593,1591,1590,1589,1587,1584] ++
  [1581,1579,1583,1582,1580,1578,1577,513,1085,1597,1084,1596,1595,1137,114,1650,1108,1107,1106,1109,1105,540,94,107,615] ++
  [604,111,115,116,1141,1623,1625,1622,1624,96,101,616,1135,1136,61,1086,539,632,1058,1056,1057,108,542,109,605] ++
  [1144,1121,1119,1122,1120,1118,1123,521,82,601,98,1638,1641,91,1642,1640,1637,1639,1636,84,87,1100,56,570,1101] ++
  [520,1545,1542,1543,1544,541,585,119,628,120,1657,1140,1655,1656,95,76,617,1132,1133,1131,1134,515,33,519,81] ++
  [62,600,113,626,1627,77,1629,1628,1626,34,1541,1537,1539,1538,1540,1536,630,1143,543,586,1654,1651,1653,1652,560] ++
  [1611,1608,1610,1607,1609,1606,1604,1605,1603,516,1562,1567,1558,1566,1561,1565,1557,1555,1564,1560,1553,1551,1563,1559,1556] ++
  [1554,1552,517,1138,1649,625,1111,1110,1113,1112,536,99,110,612,602,112,1146,631,1142,1620,1621,1618,1617,1619,104] ++
  [613,608,1648,1647,573,1598,535,1032,1030,1033,1031,589,1115,1117,1114,1116,105,588,607,1645,1646,1643,1644,546,1028] ++
  [1026,1024,1029,1025,1027,1139,538,584,118,1658,627,1099,48,1098,1096,1095,1091,1093,1097,1092,1094,514,1055,1050,1046] ++
  [1049,1054,1047,1051,1042,1044,1040,1053,1043,1045,1048,1052,1041,1570,1568,1569,537,1130,1126,610,603,1125,1128,1129,1124] ++
  [1127,518,85,598,1634,1633,1632,1631,1635,1630,599,596,58,568,1613,1612]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem tags_ok5 : tags b4_5 = tags5 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem good5 : goodWords b4_5 words5 = true := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 50000 in
theorem ok5 : fastCheck b4_5 words5 dest5 (options b4_5 tags5) cert5 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
def tags6 : List (Nat × Nat × Nat) :=
  [(2048,1,44760383),(1024,1,30906085),(512,1,56491976),(1536,2,22386368),(256,1,54295450),(2304,2,36206874),(768,2,52198280),(128,1,15982199),(2176,2,10673207),(1152,2,13866597),(64,1,65857982),(2112,2,44624190),(576,2,55372168),(320,2,53242266),(2368,3,36202778),(832,3,51145096),(32,1,65266815),(2080,2,44229695),(1056,2,29590629),(160,2,14926967),(2208,3,10667063),(1184,3,12813413),(96,2,65069118),(2144,3,44097598),(16,1,2097137),(2064,2,720177),(1040,2,1545953),(528,2,1966016),(1552,3,1414848),(272,2,1866640),(2320,3,555280),(784,3,1866624),(144,2,1302129),(2192,3,187441),(1168,3,1283681)] ++
  [(8,1,67052494),(1032,2,30868164),(520,2,56435656),(1544,3,22348480),(264,2,54272906),(776,3,52175752),(72,2,65806734),(584,3,55320968),(328,3,53223818),(840,4,51126664),(40,2,65216590),(1064,3,29556804),(104,3,65019918),(4,1,67051457),(1028,2,30873281),(516,2,56434624),(1540,3,22353600),(260,2,54270848),(772,3,52173696),(132,2,15932993),(1156,3,13833793),(20,2,2039745),(1044,3,1513153),(532,3,1908672),(1556,4,1382080),(276,3,1842048),(788,4,1842048),(148,3,1252929),(1172,4,1250881),(12,2,67044288),(1036,3,30868160),(524,3,56427456),(1548,4,22348480),(268,3,54264704),(780,4,52167552)] ++
  [(2,1,67043391),(2050,2,44695615),(1026,2,30867493),(258,2,54263834),(2306,3,36175898),(130,2,15925303),(2178,3,10616887),(1154,3,13828133),(66,2,65798206),(2114,3,44564542),(322,3,53215258),(2370,4,36175898),(34,2,65208383),(2082,3,44171327),(1058,3,29556773),(162,3,14876727),(2210,4,10616887),(1186,4,12779557),(98,3,65011774),(2146,4,44040254),(10,2,67043342),(1034,3,30867460),(266,3,54263818),(74,3,65798158),(330,4,53215242),(42,3,65208334),(1066,4,29556740),(106,4,65011726),(6,2,67043329),(1030,3,30867457),(262,3,54263808),(134,3,15925249),(1158,4,13828097),(14,3,67043328),(1038,4,30867456)] ++
  [(270,4,54263808),(1,1,65535),(2049,2,64831),(1025,2,38629),(513,2,65480),(1537,3,38592),(257,2,31642),(2305,3,31002),(769,3,31624),(129,2,56951),(2177,3,56375),(1153,3,38501),(65,2,59838),(2113,3,59710),(577,3,59784),(321,3,27034),(2369,4,26906),(833,4,27016),(33,2,58495),(2081,3,58431),(1057,3,33893),(161,3,50295),(2209,4,50231),(1185,4,33893),(97,3,57406),(2145,4,57406),(17,2,65521),(2065,3,64817),(1041,3,38625),(529,3,65472),(1553,4,38592),(273,3,31632),(2321,4,30992),(785,4,31616),(145,3,56945)] ++
  [(2193,4,56369),(1169,4,38497)]

set_option maxHeartbeats 3500000 in
def reps6 : List (Nat × Nat) :=
  [(6,785),(6,833),(6,1553),(6,2145),(6,2321),(6,2369),(10,785),(10,1169),(10,1553),(10,2193),(10,2321),(12,2145),(12,2193),(12,2209),(14,97),(14,145),(14,161),(14,273),(14,321),(14,529),(14,577),(14,769),(14,1041),(14,1057),(14,1153),(14,1537),(14,2065),(14,2081),(14,2113),(14,2177),(14,2305),(20,106),(20,2145),(20,2146),(33,270)] ++
  [(33,780),(33,788),(33,1038),(34,785),(34,788),(34,1553),(40,788),(40,2193),(42,145),(42,273),(42,276),(42,784),(42,1041),(42,1537),(42,2065),(42,2320),(65,270),(65,1038),(65,1158),(65,1172),(66,785),(66,1172),(66,1553),(72,1169),(72,1172),(74,145),(74,148),(74,273),(74,1041),(74,1168),(74,1537),(74,2192),(97,134),(97,148),(97,262)] ++
  [(97,268),(97,276),(97,524),(97,532),(97,772),(97,1030),(97,1036),(97,1044),(97,1540),(97,1544),(98,148),(98,532),(98,784),(98,1044),(98,1537),(98,1552),(104,148),(104,532),(104,1041),(104,1537),(104,1552),(104,2192),(134,273),(134,321),(134,577),(134,769),(134,1537),(134,2113),(134,2305),(134,2320),(161,262),(161,268),(161,772),(162,769),(162,772)] ++
  [(162,784),(162,1537),(257,270),(257,1038),(257,1066),(258,785),(258,1169),(258,1185),(262,273),(262,321),(262,769),(262,1041),(262,1057),(262,1153),(262,1537),(262,2081),(262,2305),(266,273),(266,1041),(266,1153),(273,1030),(273,1034),(273,1058),(273,1154),(516,2145),(524,2081),(524,2208),(769,1030),(769,1058),(772,2081)]

def codes6 := reps6.map (pairCode b4_6)

def dest6 := codes6

set_option maxHeartbeats 3500000 in
def seqs6 : List (Nat) :=
  [168882016262666589552880000979509355553179663600814008984372864905,599903058795001709221605616357026130195523806905703,33640547157523545407925596284800,1]

def words6 := seqs6.map (expandSwaps 60)

set_option maxHeartbeats 3500000 in
def cert6 : List (Nat) :=
  [34,36,35,37,39,38,40,520,518,42,41,9,6,10,8,7,538,43,561,45,44,47,48,514,512] ++
  [513,524,523,525,531,532,537,533,545,544,543,569,567,1035,1037,16,100,1094,1125,102,564,565,563,540,609] ++
  [1100,104,103,106,1083,1082,15,577,51,52,53,54,1056,1057,1055,14,73,72,67,68,69,1095,70,74,75] ++
  [77,76,78,1069,55,57,56,81,541,80,1101,1107,84,1595,59,1594,87,1110,578,1092,1104,88,89,527,61] ++
  [572,555,62,63,65,31,521,1577,1578,20,606,608,607,1074,1626,1627,573,592,1623,580,1622,1625,1624,1090,552] ++
  [550,551,1153,1665,27,130,120,1098,1126,1158,1128,549,547,546,548,642,539,1102,1670,632,554,553,26,560,558] ++
  [1569,1567,1568,29,593,596,597,594,1155,1096,1154,13,1059,584,526,585,579,1103,590,587,586,581,641,515,599] ++
  [603,66,601,602,600,12,1549,1547,1548,28,97,618,615,1106,1129,616,1070,1667,1111,1097,1105,1666,3,32,11] ++
  [129,1065,1060,1063,528,1114,1109,614,612,33,107,108,1131,1133,110,1648,112,1646,1647,1078,1077,1075,1076,17,92] ++
  [113,1138,125,1592,1593,1591,534,575,559,122,1142,635,628,1148,1048,1575,1576,1574,21,95,115,1145,644,46,1641] ++
  [82,1640,588,1642,1639,1121,1052,0,1621,1618,1619,1617,589,1616,1620,1053,1544,1546,1542,1545,1543,18,93,114,1137] ++
  [1151,1068,1146,536,1112,1140,1660,630,1071,1659,1046,1658,1602,1600,1597,1601,1067,1599,1039,1598,1596,519,1135,1586,1582] ++
  [1581,1584,1585,1583,1050,1580,1579,1,1066,568,1036,566,571,1541,1537,1539,1538,1540,1536,30,98,121,1139,1157,1127] ++
  [535,1113,1655,1657,1651,1108,1654,1130,1120,1650,1656,1653,1072,1652,1049,1649,50,1635,1632,1634,1631,1633,1630,1629,1044] ++
  [1628,4,1561,1566,1557,1565,1560,1564,1556,1554,1563,1559,1552,1550,1562,1558,1555,1553,1551,5,1062,1064,624,1026,1136] ++
  [1134,622,1027,1029,1028,1025,1024,23,1141,1093,1124,1144,620,1645,621,1644,1643,619,542,610,1099,127,1669,1149,1668] ++
  [633,1080,1079,1081,22,116,1590,1589,1588,1587,1123,562,1091,1117,1122,1116,1119,529,574,604,556,638,637,1152,639] ++
  [634,625,522,516,109,1572,1571,1573,1570,25,96,631,627,85,90,1638,582,1637,1636,2,1615,1614,1610,557,1613] ++
  [1609,1607,1604,1612,1608,1606,1611,1605,1603,1031,1034,1033,1030,1032,24,118,1047,1038,1042,1040,1051,1054,1041,1045,1058] ++
  [530,605,1664,1663,1662,1661,626,517,1061,1132,1085,1088,1086,1087,1089]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem tags_ok6 : tags b4_6 = tags6 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem good6 : goodWords b4_6 words6 = true := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 50000 in
theorem ok6 : fastCheck b4_6 words6 dest6 (options b4_6 tags6) cert6 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
def tags7 : List (Nat × Nat × Nat) :=
  [(2048,1,5594815),(1024,1,3859813),(512,1,7061448),(1536,2,2794816),(256,1,6791130),(2304,2,4529818),(768,2,6528968),(128,1,1996599),(2176,2,1332791),(1152,2,1729829),(64,1,8231678),(2112,2,5577406),(576,2,6920904),(320,2,6658778),(2368,3,4528794),(832,3,6396616),(32,1,8157247),(2080,2,5527615),(1056,2,3694629),(160,2,1863735),(2208,3,1331255),(1184,3,1597477),(96,2,8132670),(2144,3,5511230),(16,1,262129),(2064,2,89777),(1040,2,189793),(528,2,245696),(1552,3,173376),(272,2,237520),(2320,3,73360),(784,3,237504),(144,2,161585),(2192,3,22065),(1168,3,156961)] ++
  [(8,1,8382926),(1032,2,3858756),(520,2,7055816),(1544,3,2793792),(264,2,6785482),(776,3,6523336),(72,2,8227022),(584,3,6916296),(328,3,6654154),(840,4,6392008),(40,2,8153102),(1064,3,3694596),(104,3,8128526),(4,1,8382401),(1028,2,3859777),(516,2,7055296),(1540,3,2794816),(260,2,6784960),(772,3,6522816),(132,2,1992449),(1156,3,1729793),(20,2,255937),(1044,3,189761),(532,3,239552),(1556,4,173376),(276,3,231360),(788,4,231360),(148,3,157441),(1172,4,156929),(12,2,8380864),(1036,3,3858752),(524,3,7053760),(1548,4,2793792),(268,3,6783424),(780,4,6521280)] ++
  [(2,1,8380479),(2050,2,5587007),(1026,2,3858469),(130,2,1990711),(2178,3,1327159),(1154,3,1728549),(66,2,8224830),(2114,3,5570622),(34,2,8151103),(2082,3,5521471),(1058,3,3694629),(162,3,1859639),(2210,4,1327159),(1186,4,1597477),(98,3,8126526),(2146,4,5505086),(10,2,8380430),(1034,3,3858436),(74,3,8224782),(42,3,8151054),(1066,4,3694596),(106,4,8126478),(6,2,8380417),(1030,3,3858433),(134,3,1990657),(1158,4,1728513),(14,3,8380416),(1038,4,3858432),(1,1,8191),(2049,2,7871),(1025,2,1381),(513,2,8136),(1537,3,1344),(257,2,8154),(2305,3,7834)] ++
  [(769,3,8136),(129,2,5943),(2177,3,5687),(1153,3,1317),(65,2,6910),(2113,3,6846),(577,3,6856),(321,3,6874),(2369,4,6810),(833,4,6856),(33,2,6207),(2081,3,6207),(1057,3,37),(161,3,4151),(2209,4,4151),(1185,4,37),(97,3,6206),(2145,4,6206),(17,2,8177),(2065,3,7857),(1041,3,1377),(529,3,8128),(1553,4,1344),(273,3,8144),(2321,4,7824),(785,4,8128),(145,3,5937),(2193,4,5681),(1169,4,1313)]

set_option maxHeartbeats 3500000 in
def reps7 : List (Nat × Nat) :=
  [(1,1038),(2,785),(2,1553),(4,2145),(6,97),(6,273),(6,321),(6,529),(6,577),(6,769),(6,1537),(6,2113),(6,2305),(8,2193),(10,145),(10,273),(10,529),(10,1041),(10,1537),(10,2065),(12,97),(12,161),(12,1057),(12,2081),(12,2177),(14,17),(14,33),(14,65),(14,129),(14,257),(14,513),(14,1025),(14,2049),(16,106),(17,42)] ++
  [(17,74),(17,1034),(17,1064),(20,97),(20,98),(20,104),(20,2144),(32,788),(32,1553),(33,268),(33,276),(33,524),(33,532),(33,772),(33,1036),(33,1537),(33,1540),(33,1544),(33,1552),(34,276),(34,529),(34,784),(34,1537),(40,145),(40,276),(40,1041),(40,1537),(42,272),(65,134),(65,1030),(65,1156),(66,148),(66,529),(66,1537),(72,145)] ++
  [(72,148),(74,144),(96,148),(96,276),(96,532),(96,1044),(96,1537),(96,1552),(97,132),(97,260),(97,516),(97,1028),(98,528),(104,144),(104,1040),(130,529),(130,577),(130,769),(130,1537),(134,257),(134,513),(160,276),(160,772),(160,1537),(161,260),(161,516),(162,513),(257,1030),(257,1034),(257,1057),(257,1058),(257,1064),(257,1154),(257,1184),(260,1057)] ++
  [(260,1184),(260,2081),(273,1056),(276,1056),(276,2080),(321,1056),(513,1030),(513,1057),(513,1058),(513,1064),(513,1184),(516,1057),(516,2081),(516,2208),(1028,2113)]

def codes7 := reps7.map (pairCode b4_7)

def dest7 := codes7

set_option maxHeartbeats 3500000 in
def seqs7 : List (Nat) :=
  [168882016262666589552880000979509355553179663600814008984372864905,1]

def words7 := seqs7.map (expandSwaps 60)

set_option maxHeartbeats 3500000 in
def cert7 : List (Nat) :=
  [0,42,43,26,47,46,45,44,48,49,51,1,2,55,54,57,33,25,13,58,59,60,61,16,14] ++
  [19,15,17,18,34,554,555,30,90,112,111,82,604,603,605,7,589,587,586,585,584,588,545,28,91] ++
  [92,93,21,95,94,85,86,87,88,96,83,71,525,27,63,64,65,74,72,73,75,76,4,38,20] ++
  [80,78,79,81,67,66,68,39,70,69,582,581,40,35,571,573,572,570,8,596,595,515,32,631,630] ++
  [109,629,628,23,117,106,617,618,616,553,552,551,550,24,118,621,620,536,535,534,533,532,11,119,41] ++
  [3,514,513,29,89,99,97,62,600,599,598,597,5,578,580,579,568,566,569,567,9,56,608,594,530] ++
  [531,529,528,527,526,6,583,574,522,524,521,523,520,518,516,519,517,12,602,601,544,543,542,541,540] ++
  [539,538,537,512,31,627,626,108,107,625,110,623,624,22,116,104,615,613,614,612,610,609,611,113,100] ++
  [84,577,576,575,37,114,101,36,622,98,565,564,563,560,559,557,561,558,556,562,50,10,53,77,607] ++
  [606,52,593,592,591,590,549,548,547,546,115,105,103,619,102]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem tags_ok7 : tags b4_7 = tags7 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem good7 : goodWords b4_7 words7 = true := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 50000 in
theorem ok7 : fastCheck b4_7 words7 dest7 (options b4_7 tags7) cert7 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
def tags8 : List (Nat × Nat × Nat) :=
  [(2048,1,44759295),(1024,1,30932810),(512,1,56491924),(1536,2,22413056),(256,1,54310581),(2304,2,36221109),(768,2,52213396),(128,1,15953259),(2176,2,10643563),(1152,2,13856074),(64,1,65852151),(2112,2,44617975),(576,2,55366292),(320,2,53252789),(2368,3,36212917),(832,3,51155604),(32,1,65260015),(2080,2,44222703),(1056,2,29608266),(160,2,14895467),(2208,3,10635371),(1184,3,12798282),(96,2,65061095),(2144,3,44089575),(16,1,2097144),(2064,2,719096),(1040,2,1572680),(528,2,1965968),(1552,3,1441536),(272,2,1881776),(2320,3,569520),(784,3,1881744),(144,2,1273192),(2192,3,157800),(1168,3,1273160)] ++
  [(8,1,67059480),(1032,2,30883592),(520,2,56442640),(1544,3,22363904),(264,2,54277648),(776,3,52180496),(136,2,15936776),(1160,3,13839624),(24,2,2047768),(1048,3,1523464),(536,3,1916688),(1560,4,1392384),(280,3,1848848),(792,4,1848848),(152,3,1256712),(1176,4,1256712),(4,1,67045127),(1028,2,30869250),(516,2,56428292),(1540,3,22349568),(260,2,54265349),(772,3,52168196),(132,2,15926531),(1156,3,13829378),(68,2,65798663),(580,3,55312900),(324,3,53215749),(836,4,51118596),(36,2,65208583),(1060,3,29556994),(164,3,14876931),(1188,4,12779778),(100,3,65011719),(12,2,67045120),(1036,3,30869248)] ++
  [(524,3,56428288),(1548,4,22349568),(268,3,54265344),(780,4,52168192),(140,3,15926528),(1164,4,13829376),(2,1,67043583),(2050,2,44695807),(258,2,54263989),(2306,3,36176053),(130,2,15925355),(2178,3,10616939),(66,2,65798391),(2114,3,44564727),(322,3,53215413),(2370,4,36176053),(34,2,65208559),(2082,3,44171503),(162,3,14876779),(2210,4,10616939),(98,3,65011943),(2146,4,44040423),(10,2,67043352),(266,3,54263824),(138,3,15925256),(6,2,67043335),(262,3,54263813),(134,3,15925251),(70,3,65798151),(326,4,53215237),(38,3,65208327),(166,4,14876675),(102,4,65011719),(14,3,67043328),(270,4,54263808)] ++
  [(142,4,15925248),(1,1,65535),(2049,2,63743),(1025,2,65354),(513,2,65428),(1537,3,65280),(257,2,46773),(2305,3,45237),(769,3,46740),(129,2,28011),(2177,3,26731),(1153,3,27978),(65,2,54007),(2113,3,53495),(577,3,53908),(321,3,37557),(2369,4,37045),(833,4,37524),(33,2,51695),(2081,3,51439),(1057,3,51530),(161,3,18795),(2209,4,18539),(1185,4,18762),(97,3,49383),(2145,4,49383),(17,2,65528),(2065,3,63736),(1041,3,65352),(529,3,65424),(1553,4,65280),(273,3,46768),(2321,4,45232),(785,4,46736),(145,3,28008)] ++
  [(2193,4,26728),(1169,4,27976)]

set_option maxHeartbeats 3500000 in
def reps8 : List (Nat × Nat) :=
  [(6,785),(6,1553),(6,2193),(10,1553),(14,97),(14,145),(14,161),(14,529),(14,577),(14,2065),(24,102),(24,2146),(33,142),(33,270),(33,780),(33,792),(34,792),(38,145),(38,273),(38,280),(38,529),(38,784),(38,1041),(38,1537),(38,2320),(97,138),(97,140),(97,152),(97,536),(97,1540),(97,1544),(98,536),(98,1552),(129,142),(129,270)] ++
  [(134,145),(134,273),(134,577),(134,769),(134,2320),(138,577),(138,2320)]

def codes8 := reps8.map (pairCode b4_8)

def dest8 := codes8

set_option maxHeartbeats 3500000 in
def seqs8 : List (Nat) :=
  [7970385438453046331234474207087304539764831318,127526167015248741299752111181283564173224265063,9598448940735997964453629224536888650337362000360534,620267695294406758511902118072908152884720053662806,9924283124710508136190404508722783832511073289979239,153575183051775967431258038212146471791753344437142887,145366763193923053423589636136229164350998459478,2325868211102768854777434702047553321152962315623] ++
  [9052757394013601800092497714487259898625,565636640946390903220645481713519108865,2210145848147852001975707523126764050,138094883043552466606602974109737490,32152053798671856315177473,131734797266086423830053034497,1,6517]

def words8 := seqs8.map (expandSwaps 60)

set_option maxHeartbeats 3500000 in
def cert8 : List (Nat) :=
  [10,522,11,1026,1537,1024,1538,2049,2560,3,1539,1,3074,0,2,3072,1031,9,3080,3079,7,3077,4,6,5] ++
  [2051,513,3586,512,514,3584,2567,3592,516,518,1547,1546,2058,4112,4624,3612,3100,4127,4639,2061,2060,534,3591,1560,1559] ++
  [1549,1550,1548,22,2071,5136,2576,5648,1040,6176,540,28,5151,5663,2572,2574,2573,2575,532,519,1047,6165,1048,1036,1038] ++
  [1037,1039,20,2583,6677,7179,7178,6154,6687,542,32,6175,30,544,5643,535,2052,2588,2585,29,2078,6163,2073,6160,515] ++
  [23,1540,1052,1049,1050,541,1566,3095,6675,1561,1562,6672,4111,4110,4109,4108,4623,4622,4620,4621,19,531,4638,4633,4121] ++
  [4635,4123,4124,4636,4634,4122,6679,6167,4612,3617,3618,6689,6690,530,3589,1061,3098,6182,1063,4614,3105,3106,6178,6177,18] ++
  [2597,3610,6694,4102,6671,6668,6669,6670,536,6184,2072,3097,6181,2087,3113,6152,2565,3109,2066,2577,3107,3108,3111,6662,13] ++
  [2562,6159,6157,6158,6156,24,6696,3609,6693,6664,1029,3621,1554,1041,2586,3619,3620,3623,6150,4646,525,6174,6681,1555,6169] ++
  [2067,6684,6172,6683,6171,6173,6148,4119,4631,6682,6170,5120,5632,5633,5634,5122,5141,5144,5139,5138,5137,6676,6166,6663,5653] ++
  [5656,5651,5649,5650,6678,6164,6151,527,15,16,528,6147,5642,6145,2566,5671,6691,6180,6673,6162,5669,6661,14,6144,1030] ++
  [5159,6692,6179,6674,5157,5158,6161,6149,526,6656,3596,3597,3599,3598,3084,3085,3087,3086,7696,3088,2055,3092,3094,3089,3091] ++
  [3090,3096,4117,7184,3600,1543,3604,3606,3607,3601,3603,3602,3608,4629,7200,7711,7199,2076,1564,5662,5635,7171,520,7721,5657] ++
  [6183,2085,6168,7720,4120,8,7209,5145,6695,1573,6680,7208,37,4632,4647,7169,7682,7168,7170,7680,3590,7719,5658,7718,7717] ++
  [4613,4114,4625,7715,3078,7207,5146,7206,7205,4101,4113,4626,7204,7203,7704,7701,7699,7703,4103,7700,7702,7697,7698,2048,5134] ++
  [7192,7189,7187,7191,4615,7190,7188,7186,7185,1536,2062,5646,4611,2064,1552,2063,1551,5636,5637,5638,5125,5126,5127,7176,7686] ++
  [5639,7688,7174,7172,7177,7687,7175,7685,7173,6658,5133,5644,6146,5132,5645,7714,5135,5647,5659,5147,5148,5660,546,7713,545] ++
  [529,517,1575,26,34,7202,7201,33,17,538,7695,7694,7692,7693,2584,2599,41,25,2053,2065,2578,36,39,35,12] ++
  [2050,7183,7182,7181,7180,537,1541,1553,1042,2074,548,551,5670,549,547,524,7198,1043,2579,7708,7196,7707,7195,7197,5143] ++
  [5655,7706,7194,7705,7193,4096,4608,4609,4610,4098,4115,4627,4618,2054,4645,1542,4133,4134,4135,7716]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem tags_ok8 : tags b4_8 = tags8 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem good8 : goodWords b4_8 words8 = true := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 50000 in
theorem ok8 : fastCheck b4_8 words8 dest8 (options b4_8 tags8) cert8 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
def tags9 : List (Nat × Nat × Nat) :=
  [(2048,1,2797119),(1024,1,1933285),(512,1,3530696),(1536,2,1400768),(256,1,3392922),(2304,2,2262042),(768,2,3261832),(128,1,999287),(2176,2,667191),(1152,2,868197),(64,1,4114622),(2112,2,2787390),(576,2,3459208),(320,2,3326106),(2368,3,2261018),(832,3,3195016),(32,1,4078207),(2080,2,2763327),(1056,2,1849957),(160,2,932471),(2208,3,666167),(1184,3,801381),(96,2,4065342),(2144,3,2754622),(16,1,131057),(2064,2,44593),(1040,2,98273),(528,2,122816),(1552,3,90048),(272,2,116112),(2320,3,33808),(784,3,116096),(144,2,81777),(2192,3,11825),(1168,3,81761)] ++
  [(8,1,4190670),(1032,2,1929668),(520,2,3527112),(1544,3,1397184),(264,2,3391882),(776,3,3260808),(72,2,4112526),(584,3,3457160),(328,3,3326090),(840,4,3195016),(40,2,4075598),(1064,3,1847364),(104,3,4063246),(4,1,4192193),(1028,2,1931201),(516,2,3528640),(1540,3,1398720),(260,2,3392896),(772,3,3261824),(132,2,997185),(1156,3,866113),(20,2,128961),(1044,3,96193),(532,3,120768),(1556,4,88000),(276,3,116096),(788,4,116096),(148,3,79681),(1172,4,79681),(12,2,4190656),(1036,3,1929664),(524,3,3527104),(1548,4,1397184),(268,3,3391872),(780,4,3260800)] ++
  [(2,1,4190271),(2050,2,2793535),(258,2,3391514),(2306,3,2261018),(130,2,995383),(2178,3,663607),(66,2,4112446),(2114,3,2785342),(322,3,3325978),(2370,4,2261018),(34,2,4075583),(2082,3,2760767),(162,3,929847),(2210,4,663607),(98,3,4063294),(2146,4,2752574),(10,2,4190222),(266,3,3391498),(74,3,4112398),(330,4,3325962),(42,3,4075534),(106,4,4063246),(6,2,4190209),(262,3,3391488),(134,3,995329),(14,3,4190208),(270,4,3391488),(1,1,4095),(2049,2,3647),(1025,2,4069),(513,2,4040),(1537,3,4032),(257,2,1434),(2305,3,1050),(769,3,1416)] ++
  [(129,2,3959),(2177,3,3639),(1153,3,3941),(65,2,2238),(2113,3,2110),(577,3,2184),(321,3,154),(2369,4,26),(833,4,136),(33,2,2687),(2081,3,2623),(1057,3,2661),(161,3,2679),(2209,4,2615),(1185,4,2661),(97,3,2110),(2145,4,2110),(17,2,4081),(2065,3,3633),(1041,3,4065),(529,3,4032),(1553,4,4032),(273,3,1424),(2321,4,1040),(785,4,1408),(145,3,3953),(2193,4,3633),(1169,4,3937)]

set_option maxHeartbeats 3500000 in
def reps9 : List (Nat × Nat) :=
  [(1,270),(2,1553),(6,97),(6,273),(6,321),(6,529),(6,577),(8,2193),(8,2321),(10,145),(10,273),(10,529),(10,1041),(10,1537),(10,2065),(14,17),(14,33),(14,65),(14,129),(14,257),(16,106),(17,42),(17,74),(17,104),(17,262),(17,266),(20,97),(20,98),(20,104),(20,2113),(20,2144),(33,262),(33,268),(33,276),(33,772)] ++
  [(33,784),(34,276),(34,529),(40,273),(40,276),(40,784),(40,2065),(40,2320),(42,272),(65,134),(65,148),(65,262),(66,148),(66,529),(66,1537),(72,145),(72,148),(72,1168),(72,2065),(72,2192),(98,528),(104,528),(104,2064),(129,262),(129,584),(129,832),(134,257),(257,262)]

def codes9 := reps9.map (pairCode b4_9)

def dest9 := codes9 ++ [pairCode b4_7 (2,1553)]

set_option maxHeartbeats 3500000 in
def seqs9 : List (Nat) :=
  [599903058795001709221605616357026130195523806905703,595598860690382397862634283250540082599056390702439,1,8633382219327546882717607512213921]

def words9 := seqs9.map (expandSwaps 60)

set_option maxHeartbeats 3500000 in
def cert9 : List (Nat) :=
  [1,22640247087083559097494454354152327339622173591504227434559,532,541,538,540,542,539,512,534,527,535,536,519,520,11,13,20,569,15,22,21,25,24,565] ++
  [14,513,87874305329951490346144621747976768442230620697729556543,5,518,514,516,526,523,521,524,525,522,529,29,27,30,26,28,1044,48,49,568,567,1566] ++
  [17,44,46,560,517,53,54,50,1032,1031,1576,1578,1575,1574,1577,1588,1590,1587,1586,1589,557,563,1592,559,1593] ++
  [1564,1559,530,571,570,572,562,1078,1076,1075,1077,1074,566,9,1066,1064,1063,1065,1062,556,1081,47,1080,45,51] ++
  [324533150981139356261609496272284210921535,1537,37,1572,1573,1583,1584,1591,1563,16,35,34,31,41,40,42,38,1054,1052,1051,1053,1050,55,561,2] ++
  [56,57,23,1546,1545,1547,1548,1549,1550,1579,1557,564,1558,1556,1561,1025,40198207,528,545,544,543,546,547,553,551] ++
  [550,554,552,1071,1073,1072,12,1570,549,1060,548,1061,533,555,1079,1037,1038,1036,1035,1034,1033,1568,52,1067,1538] ++
  [1539,1540,1541,1030,1028,1026,1029,1027,1560,1567,1582,1580,1085,1551,1552,1553,1043,1042,1041,1040,1039,1024,1571,1569,1581] ++
  [1562,531,573,1086,574,515,1084,1083,1082,43,1069,1070,1068,10,3,1059,1058,1057,1056,1055,558,537,32,36,1585] ++
  [33,39,1047,1049,1046,1045,1048,1565,4]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem tags_ok9 : tags b4_9 = tags9 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem good9 : goodWords b4_9 words9 = true := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 50000 in
theorem ok9 : fastCheck b4_9 words9 dest9 (options b4_9 tags9) cert9 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
def tags10 : List (Nat × Nat × Nat) :=
  [(2048,1,711919),(1024,1,475124),(512,1,884529),(1536,2,343856),(256,1,849595),(2304,2,578731),(768,2,816689),(128,1,237518),(2176,2,171214),(1152,2,204740),(64,1,1022414),(2112,2,694478),(1088,2,465348),(192,2,235982),(2240,3,170190),(1216,3,203204),(32,1,32761),(2080,2,23785),(1056,2,16368),(544,2,32561),(1568,3,16176),(288,2,30393),(2336,3,21673),(800,3,30257),(160,2,8136),(2208,3,7368),(1184,3,8128),(16,1,1043286),(1040,2,469844),(528,2,879376),(1552,3,338704),(144,2,232262),(1168,3,199492),(80,2,1018182),(1104,3,461124)] ++
  [(208,3,231750),(1232,4,198980),(8,1,1042225),(1032,2,468784),(520,2,878385),(1544,3,337712),(264,2,845361),(776,3,812593),(40,2,26417),(1064,3,10032),(552,3,26417),(1576,4,10032),(296,3,26161),(808,4,26161),(24,2,1041168),(1048,3,467728),(536,3,877328),(1560,4,336656),(4,1,1040591),(2052,2,704719),(260,2,843915),(2308,3,573579),(132,2,229582),(2180,3,164046),(68,2,1016014),(2116,3,688334),(196,3,229582),(2244,4,164046),(20,2,1040454),(148,3,229446),(84,3,1015878),(212,4,229446),(12,2,1040385),(268,3,843777),(28,3,1040384)] ++
  [(2,1,1040447),(2050,2,704559),(514,2,876593),(258,2,843835),(2306,3,573483),(770,3,811057),(66,2,1015822),(2114,3,688142),(18,2,1040406),(530,3,876560),(82,3,1015814),(10,2,1040433),(522,3,876593),(266,3,843825),(778,4,811057),(26,3,1040400),(538,4,876560),(6,2,1040399),(2054,3,704527),(262,3,843787),(2310,4,573451),(70,3,1015822),(2118,4,688142),(22,3,1040390),(86,4,1015814),(14,3,1040385),(270,4,843777),(30,4,1040384),(1,1,8191),(2049,2,7407),(1025,2,8180),(513,2,7985),(1537,3,7984),(257,2,5819),(2305,3,5291)] ++
  [(769,3,5681),(129,2,8142),(2177,3,7374),(1153,3,8132),(65,2,6606),(2113,3,6350),(1089,3,6596),(193,3,6606),(2241,4,6350),(1217,4,6596),(33,2,8185),(2081,3,7401),(1057,3,8176),(545,3,7985),(1569,4,7984),(289,3,5817),(2337,4,5289),(801,4,5681),(161,3,8136),(2209,4,7368),(1185,4,8128)]

set_option maxHeartbeats 3500000 in
def reps10 : List (Nat × Nat) :=
  [(10,65),(10,129),(12,65),(12,160),(12,1025),(24,2049),(1040,2304)]

def codes10 := reps10.map (pairCode b4_10)

def dest10 := codes10 ++ [pairCode b4_7 (1,1038)]

set_option maxHeartbeats 3500000 in
def seqs10 : List (Nat) :=
  [1948370700849459405178994308097,493970888747196216302248768,1,125320803357166617498164,2311695416374355367679515889722138673881925,2131643420368872250336193508228226943833720,565636616609142230321348073293739286546,564130182551167998525336880781303362646]

def words10 := seqs10.map (expandSwaps 60)

set_option maxHeartbeats 3500000 in
def cert10 : List (Nat) :=
  [1458297916823984605871499018268011654849148045395725017095,5,5237716754075973650583304270981357317001288228871,1325977516720403818929881298399252039039188999,340297673323852718898156111531038396222735769607,514,1030,1541,4442561821657143628569473942418989063,2052,2051,1536,1538,1029,340297641381826905521519573768655882686499880967,2564,0,2,1537,2560,4,1027,1028,3072,1026] ++
  [1349658752825115115326431458386533790104793479733255,3588,517,1540,2048,1539,516,3584,1025,1024,314242403529628087203718961938244783783943,512,3076,3075]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem tags_ok10 : tags b4_10 = tags10 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem good10 : goodWords b4_10 words10 = true := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 50000 in
theorem ok10 : fastCheck b4_10 words10 dest10 (options b4_10 tags10) cert10 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
def tags11 : List (Nat × Nat × Nat) :=
  [(2048,1,171327),(1024,1,94200),(512,1,204351),(2560,2,138303),(1536,2,69176),(256,1,61428),(2304,2,36148),(1280,2,28656),(128,1,257986),(1152,2,94144),(384,2,61376),(1408,3,28608),(64,1,252079),(2112,2,170031),(576,2,202799),(2624,3,137263),(192,2,247938),(32,1,16253),(2080,2,7485),(1056,2,12152),(544,2,7741),(2592,3,7229),(1568,3,3640),(288,2,12148),(2336,3,3380),(1312,3,12144),(16,1,260048),(1040,2,92112),(272,2,59344),(1296,3,26576),(144,2,255936),(1168,3,92096),(400,3,59328),(1424,4,26560),(48,2,14160)] ++
  [(1072,3,10064),(304,3,10064),(1328,4,10064),(8,1,258763),(1032,2,90824),(520,2,201227),(1544,3,66056),(136,2,254658),(1160,3,90816),(72,2,249995),(584,3,200715),(200,3,245890),(24,2,258752),(1048,3,90816),(152,3,254656),(1176,4,90816),(4,1,258503),(2052,2,168199),(260,2,57796),(2308,3,33028),(132,2,254402),(388,3,57792),(68,2,249991),(2116,3,167943),(196,3,245890),(20,2,258496),(276,3,57792),(148,3,254400),(404,4,57792),(12,2,258243),(140,3,254146),(76,3,249987),(204,4,245890),(28,3,258240),(156,4,254144)] ++
  [(2,1,258111),(2050,2,167999),(514,2,200767),(2562,3,135231),(66,2,249903),(2114,3,167983),(578,3,200751),(2626,4,135215),(34,2,12349),(2082,3,4157),(546,3,4157),(2594,4,4157),(18,2,258064),(50,3,12304),(10,2,258059),(522,3,200715),(74,3,249867),(586,4,200715),(26,3,258048),(6,2,258055),(2054,3,167943),(70,3,249863),(2118,4,167943),(22,3,258048),(14,3,258051),(78,4,249859),(30,4,258048),(1,1,4095),(2049,2,3391),(1025,2,4088),(513,2,3647),(2561,3,3135),(1537,3,3640),(257,2,4084),(2305,3,3380)] ++
  [(1281,3,4080),(129,2,4034),(1153,3,4032),(385,3,4032),(1409,4,4032),(65,2,2223),(2113,3,2095),(577,3,2095),(2625,4,2095),(193,3,2178),(33,2,3965),(2081,3,3389),(1057,3,3960),(545,3,3645),(2593,4,3133),(1569,4,3640),(289,3,3956),(2337,4,3380),(1313,4,3952)]

set_option maxHeartbeats 3500000 in
def reps11 : List (Nat × Nat) :=
  [(6,1025),(18,65)]

def codes11 := reps11.map (pairCode b4_11)

def dest11 := codes11 ++ [pairCode b4_9 (1,270)]

set_option maxHeartbeats 3500000 in
def seqs11 : List (Nat) :=
  [523256507798162705940563865458592610305,564379434183060645622538840978586027360,9050186251096335832454744403777356514656,2311675720960645974920087692896959954232133,144485049515262612905627335353361756389667,513058374341798207518937652,541687777429607040793100760977250526021,8689789615763198188673062965199458693138] ++
  [2050422361529126054397335204427165184911241,8372104124770505452645341137261528981522,496307830227828599992357428,113920586019,543111850985193771642262068727338469633,500591396857696790504455179332965582183,2107759324913460952845533581876,375146509821335835188] ++
  [468016586498339,132249512403198473507481350181246576,1,1681554]

def words11 := seqs11.map (expandSwaps 60)

set_option maxHeartbeats 3500000 in
def cert11 : List (Nat) :=
  [88449788555448214507277472017420456776007347450267860994,19639798304283983086199606219161141280770,1,21594186659044974244940789066753039981123512581767170,4794872632881831806930244330870554626,86923430968211377724200189412576906165057722916866,21221540763724735694544502093901065762681004034,512,1024,1390739888527740564399229310508490876066281187966978,1326312912488693463351698415007679412672921602,67891044822899470423245190636749316098,278081774677057319186120127032727316586498,1182136494579433653252727339556511924226,73914114555957468372290502189300563970,1536,2048,2561,3073,21591422175901880617952749906172141200969044240998402,83080351247059961924511409096624182863175682,3585,4097,4609,2560] ++
  [1483965492260731169251945456586143857319677521343308692771766786,5120,5632,329506531442937060832537328383250194682431078914,5271257074854563692745180615735803973916938436610,1329286255150605230714088466485095903217025026,6145,6657,7168,1415219776402217072727151352487701279925447126335171789314,7680,8192,314241916125237522919193989284373202403842,298422001774754324857984142780227586,4774871495758300155392657775686672386,7681,8705,5633,9217,9728,9216,15704030912146347737090,64323710663927877610586114]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 50000 in
theorem tags_ok11 : tags b4_11 = tags11 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem good11 : goodWords b4_11 words11 = true := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 50000 in
theorem ok11 : fastCheck b4_11 words11 dest11 (options b4_11 tags11) cert11 = true := by decide +kernel

def storeCodes : List (List (List Nat)) := [codes0, codes1, codes2, codes3, codes4, codes5, codes6, codes7, codes8, codes9, codes10, codes11]
def archive := storeCodes.flatten

theorem inc0 : ∀ g ∈ dest0, g ∈ archive := by
  intro g hg
  apply List.mem_flatten.mpr
  exact ⟨codes0,List.mem_of_getElem? (by rfl : storeCodes[0]? = some codes0),hg⟩

theorem inc1 : ∀ g ∈ dest1, g ∈ archive := by
  intro g hg
  apply List.mem_flatten.mpr
  exact ⟨codes1,List.mem_of_getElem? (by rfl : storeCodes[1]? = some codes1),hg⟩

theorem inc2 : ∀ g ∈ dest2, g ∈ archive := by
  intro g hg
  apply List.mem_flatten.mpr
  exact ⟨codes2,List.mem_of_getElem? (by rfl : storeCodes[2]? = some codes2),hg⟩

theorem inc3 : ∀ g ∈ dest3, g ∈ archive := by
  intro g hg
  apply List.mem_flatten.mpr
  exact ⟨codes3,List.mem_of_getElem? (by rfl : storeCodes[3]? = some codes3),hg⟩

theorem inc4 : ∀ g ∈ dest4, g ∈ archive := by
  intro g hg
  apply List.mem_flatten.mpr
  exact ⟨codes4,List.mem_of_getElem? (by rfl : storeCodes[4]? = some codes4),hg⟩

theorem inc5 : ∀ g ∈ dest5, g ∈ archive := by
  intro g hg
  apply List.mem_flatten.mpr
  exact ⟨codes5,List.mem_of_getElem? (by rfl : storeCodes[5]? = some codes5),hg⟩

theorem inc6 : ∀ g ∈ dest6, g ∈ archive := by
  intro g hg
  apply List.mem_flatten.mpr
  exact ⟨codes6,List.mem_of_getElem? (by rfl : storeCodes[6]? = some codes6),hg⟩

theorem inc7 : ∀ g ∈ dest7, g ∈ archive := by
  intro g hg
  apply List.mem_flatten.mpr
  exact ⟨codes7,List.mem_of_getElem? (by rfl : storeCodes[7]? = some codes7),hg⟩

theorem inc8 : ∀ g ∈ dest8, g ∈ archive := by
  intro g hg
  apply List.mem_flatten.mpr
  exact ⟨codes8,List.mem_of_getElem? (by rfl : storeCodes[8]? = some codes8),hg⟩

theorem inc9 : ∀ g ∈ dest9, g ∈ archive := by
  intro g hg
  apply List.mem_flatten.mpr
  rcases List.mem_append.mp hg with hg|hg
  · exact ⟨codes9,List.mem_of_getElem? (by rfl : storeCodes[9]? = some codes9),hg⟩
  · obtain rfl := List.mem_singleton.mp hg
    exact ⟨codes7,List.mem_of_getElem? (by rfl : storeCodes[7]? = some codes7),
      List.mem_map.mpr ⟨(2,1553),by decide +kernel,rfl⟩⟩

theorem inc10 : ∀ g ∈ dest10, g ∈ archive := by
  intro g hg
  apply List.mem_flatten.mpr
  rcases List.mem_append.mp hg with hg|hg
  · exact ⟨codes10,List.mem_of_getElem? (by rfl : storeCodes[10]? = some codes10),hg⟩
  · obtain rfl := List.mem_singleton.mp hg
    exact ⟨codes7,List.mem_of_getElem? (by rfl : storeCodes[7]? = some codes7),
      List.mem_map.mpr ⟨(1,1038),by decide +kernel,rfl⟩⟩

theorem inc11 : ∀ g ∈ dest11, g ∈ archive := by
  intro g hg
  apply List.mem_flatten.mpr
  rcases List.mem_append.mp hg with hg|hg
  · exact ⟨codes11,List.mem_of_getElem? (by rfl : storeCodes[11]? = some codes11),hg⟩
  · obtain rfl := List.mem_singleton.mp hg
    exact ⟨codes9,List.mem_of_getElem? (by rfl : storeCodes[9]? = some codes9),
      List.mem_map.mpr ⟨(1,270),by decide +kernel,rfl⟩⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem archive_count : archive.length = 1319 := by decide +kernel

theorem to_archive (b : List Nat) (words T : List (List Nat)) (ts : List (Nat × Nat × Nat)) (cert : List Nat)
    (tag : tags b = ts) (hw : goodWords b words = true) (ok : fastCheck b words T (options b ts) cert = true)
    (inc : ∀ g ∈ T, g ∈ archive) (p : Nat × Nat) (hp : p ∈ options b (tags b)) :
    ∃ g ∈ archive, ∃ s, relabel s (pairCode b p) = g := by
  rw [tag] at hp
  obtain ⟨g,hg,h⟩ := fastCheck_sound b words T _ cert hw ok p hp
  exact ⟨g,inc g hg,h⟩

set_option maxHeartbeats 1500000 in
theorem all_classes : Cover15 := by
  apply cover_of_lists archive archive_count
  intro b hb p hp
  simp only [roots4,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact to_archive b4_0 words0 dest0 tags0 cert0 tags_ok0 good0 ok0 inc0 p hp
  · exact to_archive b4_1 words1 dest1 tags1 cert1 tags_ok1 good1 ok1 inc1 p hp
  · exact to_archive b4_2 words2 dest2 tags2 cert2 tags_ok2 good2 ok2 inc2 p hp
  · exact to_archive b4_3 words3 dest3 tags3 cert3 tags_ok3 good3 ok3 inc3 p hp
  · exact to_archive b4_4 words4 dest4 tags4 cert4 tags_ok4 good4 ok4 inc4 p hp
  · exact to_archive b4_5 words5 dest5 tags5 cert5 tags_ok5 good5 ok5 inc5 p hp
  · exact to_archive b4_6 words6 dest6 tags6 cert6 tags_ok6 good6 ok6 inc6 p hp
  · exact to_archive b4_7 words7 dest7 tags7 cert7 tags_ok7 good7 ok7 inc7 p hp
  · exact to_archive b4_8 words8 dest8 tags8 cert8 tags_ok8 good8 ok8 inc8 p hp
  · exact to_archive b4_9 words9 dest9 tags9 cert9 tags_ok9 good9 ok9 inc9 p hp
  · exact to_archive b4_10 words10 dest10 tags10 cert10 tags_ok10 good10 ok10 inc10 p hp
  · exact to_archive b4_11 words11 dest11 tags11 cert11 tags_ok11 good11 ok11 inc11 p hp

end OMA.Enum1319

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  exact OMA.Enum1319.all_classes
