import Witness73Part0
import Witness73Part1
import Witness73Part2
import Witness73Part3
import Witness73Part4
import Witness73Part5
import Witness73Part6
import Witness73Part7
import Witness73Part8

namespace E151Witness73
open SimpleGraph E151Witness46
set_option maxHeartbeats 3000000 in
private theorem adTail_cap (i : Fin 73) : Cert.bounded ad 73 13 (adTail i) = true := by
  fin_cases i
  · exact cap_0
  · exact cap_1
  · exact cap_2
  · exact cap_3
  · exact cap_4
  · exact cap_5
  · exact cap_6
  · exact cap_7
  · exact cap_8
  · exact cap_9
  · exact cap_10
  · exact cap_11
  · exact cap_12
  · exact cap_13
  · exact cap_14
  · exact cap_15
  · exact cap_16
  · exact cap_17
  · exact cap_18
  · exact cap_19
  · exact cap_20
  · exact cap_21
  · exact cap_22
  · exact cap_23
  · exact cap_24
  · exact cap_25
  · exact cap_26
  · exact cap_27
  · exact cap_28
  · exact cap_29
  · exact cap_30
  · exact cap_31
  · exact cap_32
  · exact cap_33
  · exact cap_34
  · exact cap_35
  · exact cap_36
  · exact cap_37
  · exact cap_38
  · exact cap_39
  · exact cap_40
  · exact cap_41
  · exact cap_42
  · exact cap_43
  · exact cap_44
  · exact cap_45
  · exact cap_46
  · exact cap_47
  · exact cap_48
  · exact cap_49
  · exact cap_50
  · exact cap_51
  · exact cap_52
  · exact cap_53
  · exact cap_54
  · exact cap_55
  · exact cap_56
  · exact cap_57
  · exact cap_58
  · exact cap_59
  · exact cap_60
  · exact cap_61
  · exact cap_62
  · exact cap_63
  · exact cap_64
  · exact cap_65
  · exact cap_66
  · exact cap_67
  · exact cap_68
  · exact cap_69
  · exact cap_70
  · exact cap_71
  · exact cap_72

/-- No 15 vertices of `G73` are independent. -/
private theorem G73_no_indep15 (T : Finset (Fin 73))
    (hind : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ad a b = false) : T.card ≤ 14 := by
  classical
  by_cases hT : T.Nonempty
  · let i := T.min' hT
    have hi : i ∈ T := T.min'_mem hT
    have hcard : (T.erase i).card ≤ 13 := by
      apply Cert.bounded_sound ad 73 13 (adTail i) _ (adTail_cap i)
      · intro j hj
        obtain ⟨hji, hjT⟩ := Finset.mem_erase.mp hj
        have hlt : i < j := lt_of_le_of_ne (T.min'_le j hjT) hji.symm
        have hnj := hind i hi j hjT hji.symm
        exact covers i j hlt hnj
      · intro a ha b hb hne
        exact hind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne
    have heq := Finset.card_erase_add_one hi
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

end E151Witness73


/-- Restrict the graph on 73 vertices to the first m vertices. -/
theorem E151Next.witness73Bound {m : ℕ} (hle : m ≤ 73) : Erdos151.H m ≤ 14 := by
  let F : SimpleGraph (Fin m) := E151Witness73.G73.comap (Fin.castLE hle)
  have hF_tri : F.CliqueFree 3 := by
    intro t ht
    apply E151Witness73.G73_triFree (t.image (Fin.castLE hle))
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact ht.isClique ha hb (fun h => huv (by rw [h]))
    · rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), ht.card_eq]
  obtain ⟨s, hs⟩ := OMA.R_Erdos151_erdos_151_R3.H_attained F hF_tri
  have hcard : (s.image (Fin.castLE hle)).card = Erdos151.H m := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), hs.card_eq]
  have h14 : (s.image (Fin.castLE hle)).card ≤ 14 := by
    apply E151Witness73.G73_no_indep15
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact Bool.eq_false_iff.mpr (hs.isIndepSet ha hb (fun he => hxy (congrArg (Fin.castLE hle) he)))
  omega

#print axioms E151Next.witness73Bound
