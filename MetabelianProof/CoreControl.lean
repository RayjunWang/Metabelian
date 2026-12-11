import MetabelianProof.CoreStages
import Mathlib.Algebra.Group.Subgroup.Pointwise

set_option autoImplicit false

namespace MetabelianHyperfinite
open Set
open scoped Pointwise

namespace Controlled

variable {G : Type*} [Group G] {A H H' : Subgroup G} {C D : Set G}

theorem mono (hC : Controlled A H C) (hDC : D ⊆ C) : Controlled A H D := by
  obtain ⟨K,hKA,hK,F,hF,hFH,hCF⟩ := hC
  exact ⟨K,hKA,hK,F,hF,hFH,hDC.trans hCF⟩

theorem mono_ambient (hC : Controlled A H C) (hHH' : H ≤ H') : Controlled A H' C := by
  obtain ⟨K,hKA,hK,F,hF,hFH,hCF⟩ := hC
  exact ⟨K,hKA,hK,F,hF,hFH.trans hHH',hCF⟩

theorem of_finite (hC : C.Finite) (hCH : C ⊆ (H : Set G)) : Controlled A H C := by
  refine ⟨⊥,bot_le,Subgroup.FG.bot,C,hC,hCH,?_⟩
  intro x hx
  exact ⟨1,Subgroup.one_mem _,x,hx,one_mul _⟩

theorem subset_ambient (hC : Controlled A H C) (hAH : A ≤ H) : C ⊆ (H : Set G) := by
  obtain ⟨K,hKA,hK,F,hF,hFH,hCF⟩ := hC
  intro x hx
  obtain ⟨k,hk,f,hf,rfl⟩ := hCF hx
  exact H.mul_mem (hAH (hKA hk)) (hFH hf)

theorem inter_ambient (hC : Controlled A H C) (hAH' : A ≤ H') :
    Controlled A H' (C ∩ (H' : Set G)) := by
  obtain ⟨K,hKA,hK,F,hF,hFH,hCF⟩ := hC
  refine ⟨K,hKA,hK,F ∩ (H' : Set G),hF.inter_of_left _,inter_subset_right,?_⟩
  rintro x ⟨hx,hxH⟩
  obtain ⟨k,hk,f,hf,rfl⟩ := hCF hx
  have hff := H'.mul_mem (H'.inv_mem (hAH' (hKA hk))) hxH
  exact ⟨k,hk,f,⟨hf,by change f ∈ H'; simpa only [inv_mul_cancel_left] using hff⟩,rfl⟩

theorem union (hC : Controlled A H C) (hD : Controlled A H D) :
    Controlled A H (C ∪ D) := by
  obtain ⟨K,hKA,hK,F,hF,hFH,hCF⟩ := hC
  obtain ⟨J,hJA,hJ,T,hT,hTH,hDT⟩ := hD
  refine ⟨K ⊔ J,sup_le hKA hJA,hK.sup hJ,F ∪ T,hF.union hT,union_subset hFH hTH,?_⟩
  intro x hx
  rcases hx with hx|hx
  · obtain ⟨k,hk,f,hf,rfl⟩ := hCF hx
    exact ⟨k,(show K ≤ K ⊔ J from le_sup_left) hk,f,Or.inl hf,rfl⟩
  · obtain ⟨j,hj,t,ht,rfl⟩ := hDT hx
    exact ⟨j,(show J ≤ K ⊔ J from le_sup_right) hj,t,Or.inr ht,rfl⟩

private theorem fg_map {K : Subgroup G} (hK : K.FG) (ρ : G →* G) : (K.map ρ).FG := by
  classical
  obtain ⟨T,hT⟩ := hK
  exact ⟨T.image ρ, by rw [← hT, ρ.map_closure, Finset.coe_image]⟩

variable [A.Normal]

private theorem conjugated_fg_subgroup {K : Subgroup G} (F : Set G) (hF : F.Finite)
    (hKA : K ≤ A) (hK : K.FG) :
    ∃ J : Subgroup G, J ≤ A ∧ J.FG ∧
      ∀ f ∈ F, ∀ k ∈ K, f*k*f⁻¹ ∈ J := by
  let conj := fun f : G => K.map (MulAut.conj f).toMonoidHom
  let J := ⨆ f ∈ F, conj f
  have hA : ∀ f, conj f ≤ A := by
    rintro f _ ⟨k,hk,rfl⟩
    exact (inferInstance : A.Normal).conj_mem k (hKA hk) f
  refine ⟨J,iSup_le fun f => iSup_le fun _ => hA f,
    Subgroup.FG.biSup hF conj (fun f _ => fg_map hK (MulAut.conj f).toMonoidHom),?_⟩
  intro f hf k hk
  have hle : conj f ≤ J := (le_iSup (fun _ : f ∈ F => conj f) hf).trans
    (le_iSup (fun t => ⨆ _ : t ∈ F, conj t) f)
  exact hle ⟨k,hk,rfl⟩

theorem mul (hC : Controlled A H C) (hD : Controlled A H D) :
    Controlled A H (C*D) := by
  obtain ⟨K,hKA,hK,F,hF,hFH,hCF⟩ := hC
  obtain ⟨J,hJA,hJ,T,hT,hTH,hDT⟩ := hD
  obtain ⟨U,hUA,hU,hFU⟩ := conjugated_fg_subgroup F hF hJA hJ
  refine ⟨K ⊔ U,sup_le hKA hUA,hK.sup hU,F*T,hF.mul hT,?_,?_⟩
  · rintro x ⟨f,hf,t,ht,rfl⟩
    exact H.mul_mem (hFH hf) (hTH ht)
  · rintro x ⟨a,ha,b,hb,rfl⟩
    obtain ⟨k,hk,f,hf,rfl⟩ := hCF ha
    obtain ⟨j,hj,t,ht,rfl⟩ := hDT hb
    refine ⟨k*(f*j*f⁻¹), (K ⊔ U).mul_mem
       ((show K ≤ K ⊔ U from le_sup_left) hk) ((show U ≤ K ⊔ U from le_sup_right) (hFU f hf j hj)),
      f*t, Set.mul_mem_mul hf ht,?_⟩
    simp [mul_assoc]

theorem inv (hC : Controlled A H C) : Controlled A H C⁻¹ := by
  obtain ⟨K,hKA,hK,F,hF,hFH,hCF⟩ := hC
  obtain ⟨J,hJA,hJ,hFJ⟩ := conjugated_fg_subgroup F⁻¹ hF.inv hKA hK
  refine ⟨J,hJA,hJ,F⁻¹,hF.inv,fun f hf => ?_,?_⟩
  · change f ∈ H
    simpa only [inv_inv] using H.inv_mem (hFH hf)
  intro x hx
  obtain ⟨k,hk,f,hf,he⟩ := hCF hx
  have hfg : f⁻¹ ∈ F⁻¹ := by simpa using hf
  refine ⟨f⁻¹*k⁻¹*(f⁻¹)⁻¹,hFJ _ hfg _ (K.inv_mem hk),f⁻¹,hfg,?_⟩
  simpa [mul_assoc] using congrArg Inv.inv he

end Controlled

end MetabelianHyperfinite
