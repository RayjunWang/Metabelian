import MetabelianProof.CutWord
import MetabelianProof.CoreLabels
import HirschProof.FiniteComponentColoring

set_option autoImplicit false

namespace MetabelianHyperfinite.CoverSlots

open Set LocalHirschHyperfinite PaletteWord

variable {G Γ X : Type*} [Group G] [Countable G] [CommGroup Γ] [Countable Γ]
variable [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]
variable [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]

local instance slotAction : MulAction (G × Γ) (X × Γ) where
  smul g s := (g.1 • s.1, g.2 * s.2)
  one_smul s := Prod.ext (one_smul G s.1) (one_mul s.2)
  mul_smul g k s := Prod.ext (mul_smul g.1 k.1 s.1) (mul_assoc g.2 k.2 s.2)

local instance slotMeasurableAction : MeasurableConstSMul (G × Γ) (X × Γ) :=
  ⟨fun g => ((measurable_const_smul g.1).comp measurable_fst).prodMk
    ((measurable_of_countable (fun v : Γ => g.2 * v)).comp measurable_snd)⟩

variable (F : Finset G) (π : G → Γ)

private noncomputable def tags : Finset (G × Γ) := by
  classical
  exact F.image (fun g => (g,(π g)⁻¹))

private theorem tags_inv (hF : ∀ g ∈ F, g⁻¹ ∈ F) (hπ : ∀ g ∈ F, π g⁻¹ = (π g)⁻¹) :
    ∀ ⦃g⦄, g ∈ tags F π → g⁻¹ ∈ tags F π := by
  classical
  intro u hu
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hu
  exact Finset.mem_image.mpr ⟨g⁻¹,hF g hg,by simp [hπ g hg]⟩

noncomputable def near (hF : ∀ g ∈ F, g⁻¹ ∈ F) (hπ : ∀ g ∈ F, π g⁻¹ = (π g)⁻¹) :
    BorelNear (X × Γ) := wordNear (tags F π) (tags_inv F π hF hπ)

theorem near_one_iff {hF : ∀ g ∈ F, g⁻¹ ∈ F} {hπ : ∀ g ∈ F, π g⁻¹ = (π g)⁻¹}
    {u v : X × Γ} : (near F π hF hπ).near 1 u v ↔ u = v ∨
      ∃ g ∈ F, g • u.1 = v.1 ∧ u.2 * (π g)⁻¹ = v.2 := by
  classical
  change (wordNear (tags F π) _).near 1 u v ↔ _
  rw [wordNear_near_iff]
  constructor
  · rintro ⟨a,⟨w,hw,hTags,rfl⟩,hEq⟩
    cases w with
    | nil => exact Or.inl (by simpa using hEq)
    | cons t w =>
      have hw' : w = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hw; omega)
      subst w
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp (hTags _ List.mem_cons_self)
      simp only [List.prod_cons,List.prod_nil,mul_one] at hEq
      change (g • u.1, (π g)⁻¹ * u.2) = v at hEq
      exact Or.inr ⟨g,hg,congrArg Prod.fst hEq, by simpa only [mul_comm] using congrArg Prod.snd hEq⟩
  · rintro (rfl | ⟨g,hg,hx,hv⟩)
    · exact ⟨1,word_one _ _,one_smul _ _⟩
    · refine ⟨(g,(π g)⁻¹),isWord_single (Finset.mem_image.mpr ⟨g,hg,rfl⟩),?_⟩
      change (g • u.1,(π g)⁻¹ * u.2) = v
      exact Prod.ext hx ((mul_comm _ _).trans hv)

variable (U : Set X) (V : Finset Γ) (σ : Γ → G)

def domain : Set (X × Γ) := U ×ˢ (V : Set Γ)

def associated (s : X × Γ) : X := σ s.2 • s.1

theorem measurable_associated : Measurable (associated σ (X := X)) := by
  intro A hA
  have he : (associated σ (X := X)) ⁻¹' A =
      ⋃ v : Γ, (fun s : X × Γ => σ v • s.1) ⁻¹' A ∩ Prod.snd ⁻¹' {v} := by
    ext s
    simp only [associated, mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨s.2,h,rfl⟩, fun ⟨v,h,hv⟩ => hv ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun v => (hA.preimage ((measurable_const_smul (σ v)).comp measurable_fst)).inter
    ((measurableSet_singleton v).preimage measurable_snd)

variable {F π U V σ}
variable {hF : ∀ g ∈ F, g⁻¹ ∈ F} {hπ : ∀ g ∈ F, π g⁻¹ = (π g)⁻¹}

theorem comp_associated {D : BorelNear X} {W : Set X} {a b : ℕ}
    (hW : MapsTo (associated σ) (domain U V) W)
    (hstep : ∀ ⦃x : X⦄ ⦃v : Γ⦄ ⦃g : G⦄, x ∈ U → g • x ∈ U → v ∈ V →
      v * (π g)⁻¹ ∈ V → g ∈ F →
      D.near a (σ v • x) (σ (v * (π g)⁻¹) • (g • x)))
    (hD : D.boundComp W a b) {s t : X × Γ}
    (hst : (near F π hF hπ).comp 1 (domain U V) s t) :
    D.near b (associated σ s) (associated σ t) := by
  apply hD
  apply (near F π hF hπ).comp_map (associated σ) hW _ hst
  intro u v hu hv huv
  rcases (near_one_iff F π).mp huv with rfl | ⟨g,hg,hx,hv'⟩
  · exact D.refl _ _
  · have hp : (g • u.1,u.2 * (π g)⁻¹) = v := Prod.ext hx hv'
    rw [← hp]
    exact hstep hu.1 (hx.symm ▸ hv.1) hu.2 (hv'.symm ▸ hv.2) hg

theorem exists_component_representative {D : BorelNear X} {W : Set X} {a b : ℕ}
    (hU : MeasurableSet U) (hW : MapsTo (associated σ) (domain U V) W)
    (hstep : ∀ ⦃x : X⦄ ⦃v : Γ⦄ ⦃g : G⦄, x ∈ U → g • x ∈ U → v ∈ V →
      v * (π g)⁻¹ ∈ V → g ∈ F →
      D.near a (σ v • x) (σ (v * (π g)⁻¹) • (g • x)))
    (hD : D.boundComp W a b) :
    ∃ rep : X × Γ → X, Measurable rep ∧
      (∀ t ∈ domain U V, D.near b (associated σ t) (rep t)) ∧
      ∀ ⦃s t⦄, (near F π hF hπ).comp 1 (domain U V) s t → rep s = rep t := by
  classical
  let N := near F π hF hπ (X := X)
  have hMaps {s t : X × Γ} (hst : N.comp 1 (domain U V) s t) :
      D.near b (associated σ s) (associated σ t) := comp_associated hW hstep hD hst
  obtain ⟨n,hn⟩ := D.uniformly_finite b
  have hSmall : N.boundComp (domain U V) 1 (n*V.card) := by
    simpa only [one_mul] using N.boundComp_of_small (r := 1) (A := domain U V) (N := n*V.card) (by
      intro s
      obtain ⟨Uₛ,hUs,hC⟩ := hn (associated σ s)
      let t := (Uₛ.product V).image (fun p => ((σ p.2)⁻¹ • p.1,p.2))
      refine ⟨t,(Finset.card_image_le.trans (by
        change (Uₛ ×ˢ V).card ≤ _
        rw [Finset.card_product]
        exact Nat.mul_le_mul_right _ hUs)),?_⟩
      intro z hsz
      refine Finset.mem_image.mpr ⟨(associated σ z,z.2),
        Finset.mem_product.mpr ⟨hC _ (hMaps hsz),(N.comp_end hsz).2⟩,?_⟩
      exact Prod.ext (inv_smul_smul _ _) rfl)
  obtain ⟨p,hp,hpt,hpc⟩ := N.exists_measurable_component_representative
    (hU.prod (MeasurableSet.of_discrete (s := (V : Set Γ)))) hSmall
  exact ⟨associated σ ∘ p,(measurable_associated σ).comp hp,
    fun t ht => hMaps (hpt t ht), fun s t hst => congrArg (associated σ) (hpc hst)⟩

end MetabelianHyperfinite.CoverSlots
