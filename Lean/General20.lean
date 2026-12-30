import EightCore
import Matching8
import Frontier49

namespace E151Next
open SimpleGraph Finset E151Bounded E151Bounded.Link11 OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ}

theorem blocked_twenty_of_pairs (solve : FourChoice) (G R : SimpleGraph (Fin n))
    (sub : R ≤ G) (tf : R.CliqueFree 3) (S T : Finset (Fin n)) (st : S ⊆ T)
    (blocked : Blocked G R S) :
    20 ≤ ∑ x ∈ T, (T.filter (G.Adj x)).card := by
  by_contra! small
  have tight : (∑ x ∈ T, (T.filter (G.Adj x)).card) ≤ 18 := by
    let F : SimpleGraph T := G.comap (fun x : T => x.val)
    have hv : vol F = ∑ x ∈ T, (T.filter (G.Adj x)).card := by
      unfold vol
      rw [← sum_attach T (fun x => (T.filter (G.Adj x)).card)]
      apply sum_congr rfl
      intro x _
      rw [card_filter,card_filter,← sum_attach T (fun y => if G.Adj x.val y then (1 : ℕ) else 0)]
      apply sum_congr rfl
      intro y _
      simp [F]
    obtain ⟨k,hk⟩ := vol_even F
    omega
  obtain ⟨K,hk,bk,h8,mix,_,_⟩ := critical_profile G R sub tf st blocked tight
  have kt := hk.trans st
  let A : SimpleGraph K := R.comap (fun x : K => x.val)
  let B : SimpleGraph K := {
    Adj := fun x y => G.Adj x.val y.val ∧ ¬ R.Adj x.val y.val
    symm := ⟨fun _ _ h => ⟨h.1.symm,fun r => h.2 r.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hA (x : K) : ∃ y, A.Adj x y := by
    obtain ⟨y,hy,hxy,_⟩ := mix x x.property
    exact ⟨⟨y,hy⟩,hxy⟩
  have hB (x : K) : ∃ y, B.Adj x y := by
    obtain ⟨_,_,_,y,hy,hxy,hno,_⟩ := mix x x.property
    exact ⟨⟨y,hy⟩,hxy,hno⟩
  have nt (x y z : K) (hxy : G.Adj x y) (hzx : G.Adj z x) (hzy : G.Adj z y) : False :=
    (triangle_excess G R sub tf st blocked (kt x.property) (kt y.property)
      (kt z.property) hxy hzx.symm hzy.symm).not_ge tight
  have hab : Compatible A B := by
    constructor
    · exact fun _ _ ha hb => hb.2 ha
    · exact fun x y z hxy hzx hzy => nt x y z (sub hxy) hzx.1 hzy.1
  have hba : Compatible B A := by
    constructor
    · exact fun _ _ hb ha => hb.2 ha
    · exact fun x y z hxy hzx hzy => nt x y z hxy.1 (sub hzx) (sub hzy)
  have hv (x : K) : (univ.filter (A.Adj x)).card + (@Finset.filter (↥K) (B.Adj x) (fun _ => Classical.propDecidable _) univ).card =
      (K.filter (G.Adj x.val)).card := by
    rw [card_filter,card_filter,card_filter,← sum_add_distrib]
    rw [← sum_attach K (fun y => if G.Adj x.val y then (1 : ℕ) else 0)]
    change (∑ y ∈ K.attach, _) = _
    apply sum_congr rfl
    intro y _
    have axy : A.Adj x y ↔ R.Adj x.val y.val := Iff.rfl
    have bxy : B.Adj x y ↔ G.Adj x.val y.val ∧ ¬ R.Adj x.val y.val := Iff.rfl
    simp only [axy,bxy]
    by_cases h : R.Adj x.val y.val
    · simp [h,sub h]
    · simp [h]
  have total : vol A + vol B ≤ 18 := by
    unfold vol
    rw [← sum_add_distrib]
    calc
      _ = ∑ x ∈ K.attach, (K.filter (G.Adj x.val)).card := sum_congr rfl (fun x _ => hv x)
      _ = ∑ x ∈ K, (K.filter (G.Adj x)).card := sum_attach K (fun x => (K.filter (G.Adj x)).card)
      _ ≤ ∑ x ∈ K, (T.filter (G.Adj x)).card := sum_le_sum (fun _ _ => card_le_card (filter_subset_filter _ kt))
      _ ≤ ∑ x ∈ T, (T.filter (G.Adj x)).card := sum_le_sum_of_subset kt
      _ ≤ 18 := tight
  have lab : Label8 := by
    intro W inst M h one
    exact label_matching M h one
  obtain ⟨P,red,blue⟩ := good_eight lab solve A B (by simpa using h8) hA hB hab hba total
  let S := K.filter fun x => ∃ hx : x ∈ K, P ⟨x,hx⟩
  apply bk
  refine ⟨S,filter_subset _ _, ?_, ?_⟩
  · intro x hx y hy _ hxy
    obtain ⟨hxK,hpx⟩ := (mem_filter.mp (show x ∈ S from hx)).2
    obtain ⟨hyK,hpy⟩ := (mem_filter.mp (show y ∈ S from hy)).2
    exact red ⟨x,hxK⟩ ⟨y,hyK⟩ hxy hpx hpy
  · intro q hq hm
    obtain ⟨x,hx⟩ := hq
    have xK := hm.1.1 hx
    have pair : ∃ y ∈ q, G.Adj x y := by
      by_contra no
      obtain ⟨w,hw,hr,_⟩ := mix x xK
      have cl : G.IsClique ((insert w q : Finset (Fin n)) : Set (Fin n)) := by
        rw [coe_insert]
        apply hm.1.2.insert
        intro z hz _
        by_cases eq : x = z
        · subst z
          exact (sub hr).symm
        exact (no ⟨z,hz,hm.1.2 hx hz eq⟩).elim
      have hwq : w ∈ q := hm.2 ⟨insert_subset hw hm.1.1,cl⟩ (subset_insert _ _) (mem_insert_self _ _)
      exact no ⟨w,hwq,sub hr⟩
    obtain ⟨y,hy,gxy⟩ := pair
    have yK := hm.1.1 hy
    by_cases rxy : R.Adj x y
    · exact Or.inr ⟨x,hx,y,hy,rxy⟩
    left
    rcases blue ⟨x,xK⟩ ⟨y,yK⟩ ⟨gxy,rxy⟩ with p|p
    · exact ⟨x,hx,mem_filter.mpr ⟨xK,xK,p⟩⟩
    · exact ⟨y,hy,mem_filter.mpr ⟨yK,yK,p⟩⟩

theorem from49_of_pairs (solve : FourChoice) {n : ℕ} (hn : 49 ≤ n) (hs : Erdos151.H n ≤ 11)
    (original : SimpleGraph (Fin n)) :
    original.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_cases hl : Erdos151.H n ≤ 10
  · exact at_most_ten hl original
  have he : Erdos151.H n = 11 := by omega
  obtain ⟨G, _, _, keeps, diam⟩ := saturate_triangles original
  apply (transversal_mono_cliques original G keeps).trans
  by_contra fail
  have D : DegreeData G := by
    refine ⟨diam, ?_, ?_⟩
    · intro u v C cover
      rw [← he]
      by_contra! large
      exact fail ((union_of_two_neighbors G u v C cover).trans (Nat.sub_le_sub_left large _))
    · intro u
      rw [← he]
      exact lt_of_not_ge (fun h => fail (neighborhood_bound G u h))
  have no : ¬ ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
      ∀ q, G.IsBigMaximalClique q → ∃ x ∈ q, ∃ y ∈ q, F.Adj x y := by
    rintro ⟨F,tf,hit⟩
    exact fail (bound_of_hitting G F tf hit)
  obtain ⟨U,hu,hcore⟩ := bad_core sevenExtension G no
  have K : CoreData G U := by
    refine ⟨hu, fun u h => (hcore u h).1, ?_⟩
    intro u h
    obtain ⟨_,R,sub,tf,blocked⟩ := hcore u h
    exact link18 G R u U sub tf blocked
  obtain ⟨u,hU,_,ht⟩ := Frontier49.exists_tight G D K hn
  obtain ⟨_,R,sub,tf,blk⟩ := hcore u hU
  have abs : 20 ≤ linkSum G u := blocked_twenty_of_pairs solve G R sub tf
    (U.filter (G.Adj u)) (N G u) (filter_subset_filter _ (subset_univ _)) blk
  omega

end E151Next
#print axioms E151Next.from49_of_pairs
