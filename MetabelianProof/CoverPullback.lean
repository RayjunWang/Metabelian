import MetabelianProof.CoreLabels

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace MetabelianHyperfinite

open Set

variable {G X Γ : Type*} [Group G] [MulAction G X]

/-- Labels for testing two selected translates of a pair. -/
def stackedTestLabels (V : Finset Γ) (σ : Γ → G) (S : Set G) : Set G :=
  {g | ∃ v ∈ V, ∃ w ∈ V, ∃ s ∈ S, g = σ v * s * (σ w)⁻¹}

/-- Labels for projecting a cell pair back from two selected translates. -/
def pulledLabels (V : Finset Γ) (σ : Γ → G) (L : Set G) : Set G :=
  {g | ∃ v ∈ V, ∃ w ∈ V, ∃ l ∈ L, g = (σ v)⁻¹ * l * σ w}

theorem stackedTestLabels_subset (V : Finset Γ) (σ : Γ → G) {S : Set G}
    {H : Subgroup G} (hσ : ∀ v ∈ V, σ v ∈ H) (hS : S ⊆ H) :
    stackedTestLabels V σ S ⊆ H := by
  rintro g ⟨v, hv, w, hw, s, hs, rfl⟩
  exact H.mul_mem (H.mul_mem (hσ v hv) (hS hs)) (H.inv_mem (hσ w hw))

theorem pulledLabels_subset (V : Finset Γ) (σ : Γ → G) {L : Set G}
    {H : Subgroup G} (hσ : ∀ v ∈ V, σ v ∈ H) (hL : L ⊆ H) :
    pulledLabels V σ L ⊆ H := by
  rintro g ⟨v, hv, w, hw, l, hl, rfl⟩
  exact H.mul_mem (H.mul_mem (H.inv_mem (hσ v hv)) (hL hl)) (hσ w hw)

theorem stackedTestLabels_one (V : Finset Γ) (σ : Γ → G) {S : Set G}
    (hV : V.Nonempty) (hS : 1 ∈ S) : 1 ∈ stackedTestLabels V σ S := by
  obtain ⟨v, hv⟩ := hV
  exact ⟨v, hv, v, hv, 1, hS, by simp⟩

theorem stackedTestLabels_inv (V : Finset Γ) (σ : Γ → G) {S : Set G}
    (hS : ∀ ⦃s⦄, s ∈ S → s⁻¹ ∈ S) {g : G} (hg : g ∈ stackedTestLabels V σ S) :
    g⁻¹ ∈ stackedTestLabels V σ S := by
  obtain ⟨v, hv, w, hw, s, hs, rfl⟩ := hg
  exact ⟨w, hw, v, hv, s⁻¹, hS hs, by simp [mul_assoc]⟩

theorem stackedTestLabels_finite (V : Finset Γ) (σ : Γ → G) {S : Set G} (hS : S.Finite) :
    (stackedTestLabels V σ S).Finite := by
  have he : stackedTestLabels V σ S =
      ⋃ v : (V : Set Γ), ⋃ w : (V : Set Γ), (fun s => σ v.val * s * (σ w.val)⁻¹) '' S := by
    ext g
    simp only [stackedTestLabels, mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨v, hv, w, hw, s, hs, rfl⟩
      exact ⟨⟨v, hv⟩, ⟨w, hw⟩, s, hs, rfl⟩
    · rintro ⟨v, w, s, hs, rfl⟩
      exact ⟨v.val, v.property, w.val, w.property, s, hs, rfl⟩
  rw [he]
  exact finite_iUnion fun v => finite_iUnion fun w => hS.image _

theorem pulledLabels_finite (V : Finset Γ) (σ : Γ → G) {L : Set G} (hL : L.Finite) :
    (pulledLabels V σ L).Finite := by
  have he : pulledLabels V σ L =
      ⋃ v : (V : Set Γ), ⋃ w : (V : Set Γ), (fun l => (σ v.val)⁻¹ * l * σ w.val) '' L := by
    ext g
    simp only [pulledLabels, mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨v, hv, w, hw, l, hl, rfl⟩
      exact ⟨⟨v, hv⟩, ⟨w, hw⟩, l, hl, rfl⟩
    · rintro ⟨v, w, l, hl, rfl⟩
      exact ⟨v.val, v.property, w.val, w.property, l, hl, rfl⟩
  rw [he]
  exact finite_iUnion fun v => finite_iUnion fun w => hL.image _

theorem moveRel_stackedTestLabels (V : Finset Γ) (σ : Γ → G) {S : Set G} {v w : Γ}
    (hv : v ∈ V) (hw : w ∈ V) {x y : X} (h : moveRel S x y) :
    moveRel (stackedTestLabels V σ S) (σ v • x) (σ w • y) := by
  obtain ⟨s, hs, hxy⟩ := h
  exact ⟨σ w * s * (σ v)⁻¹, ⟨w, hw, v, hv, s, hs, rfl⟩,
    by rw [mul_smul, inv_smul_smul, mul_smul, hxy]⟩

theorem moveRel_pulledLabels (V : Finset Γ) (σ : Γ → G) {L : Set G} {v w : Γ}
    (hv : v ∈ V) (hw : w ∈ V) {x y : X} (h : moveRel L (σ v • x) (σ w • y)) :
    moveRel (pulledLabels V σ L) x y := by
  obtain ⟨l, hl, hxy⟩ := h
  exact ⟨(σ w)⁻¹ * l * σ v, ⟨w, hw, v, hv, l, hl, rfl⟩,
    by rw [mul_smul, mul_smul, hxy, inv_smul_smul]⟩

/-- The union of the images of the root domain under all chart slots. -/
def slotImage (U : Set X) (V : Finset Γ) (σ : Γ → G) : Set X :=
  {y | ∃ x ∈ U, ∃ v ∈ V, σ v • x = y}

theorem mem_slotImage {U : Set X} {V : Finset Γ} {σ : Γ → G} {v : Γ}
    (hv : v ∈ V) {x : X} (hx : x ∈ U) : σ v • x ∈ slotImage U V σ :=
  ⟨x, hx, v, hv, rfl⟩

theorem measurableSet_slotImage [MeasurableSpace X] [MeasurableConstSMul G X]
    {U : Set X} (hU : MeasurableSet U) (V : Finset Γ) (σ : Γ → G) :
    MeasurableSet (slotImage U V σ) := by
  have he : slotImage U V σ =
      ⋃ v : (V : Set Γ), (fun y => (σ v.val)⁻¹ • y) ⁻¹' U := by
    ext y
    simp only [slotImage, mem_ofPred_eq, mem_iUnion, mem_preimage]
    exact ⟨fun ⟨x, hx, v, hv, hxy⟩ => ⟨⟨v, hv⟩, by rwa [← hxy, inv_smul_smul]⟩,
      fun ⟨v, hv⟩ => ⟨(σ v.val)⁻¹ • y, hv, v.val, v.property, smul_inv_smul _ _⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun v => hU.preimage (measurable_const_smul (σ v.val)⁻¹)

namespace CellFamily

variable [MeasurableSpace X] [MeasurableConstSMul G X]

/-- Pull back cells through a finite family of translates. The same-family test
identifies the two lifts whenever more than one slot sees a point. -/
def pullbackFinite (U : Set X) (hU : MeasurableSet U)
    (V : Finset Γ) (σ : Γ → G) (S₀ : Set G) (h₁ : 1 ∈ S₀)
    (F : CellFamily G X) (hSep : F.Separated (moveRel (stackedTestLabels V σ S₀))) : CellFamily G X where
  support := {x | x ∈ U ∧ ∃ v ∈ V, σ v • x ∈ F.support}
  rel x y := x ∈ U ∧ y ∈ U ∧ ∃ v ∈ V, ∃ w ∈ V, F.rel (σ v • x) (σ w • y)
  measurable_support := by
    have he : {x | x ∈ U ∧ ∃ v ∈ V, σ v • x ∈ F.support} =
        U ∩ ⋃ v : (V : Set Γ), (fun x => σ v.val • x) ⁻¹' F.support := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_preimage]
      exact and_congr_right fun _ => ⟨fun ⟨v, hv, h⟩ => ⟨⟨v, hv⟩, h⟩, fun ⟨v, h⟩ => ⟨v.val, v.property, h⟩⟩
    rw [he]
    exact hU.inter (MeasurableSet.iUnion fun v => F.measurable_support.preimage (measurable_const_smul _))
  measurable_rel := by
    have he : {p : X × X | p.1 ∈ U ∧ p.2 ∈ U ∧ ∃ v ∈ V, ∃ w ∈ V, F.rel (σ v • p.1) (σ w • p.2)} =
        (U ×ˢ U) ∩ ⋃ v : (V : Set Γ), ⋃ w : (V : Set Γ),
          (fun p : X × X => (σ v.val • p.1, σ w.val • p.2)) ⁻¹' {p : X × X | F.rel p.1 p.2} := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_iUnion, mem_preimage]
      exact ⟨fun ⟨hp, hq, v, hv, w, hw, h⟩ => ⟨⟨hp, hq⟩, ⟨v, hv⟩, ⟨w, hw⟩, h⟩,
        fun ⟨⟨hp, hq⟩, v, w, h⟩ => ⟨hp, hq, v.val, v.property, w.val, w.property, h⟩⟩
    rw [he]
    exact (hU.prod hU).inter (MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun w =>
      F.measurable_rel.preimage (((measurable_const_smul (σ v.val)).comp measurable_fst).prodMk
        ((measurable_const_smul (σ w.val)).comp measurable_snd)))
  endpoints_mem := by
    rintro x y ⟨hx, hy, v, hv, w, hw, h⟩
    exact ⟨⟨hx, v, hv, (F.endpoints_mem h).1⟩, ⟨hy, w, hw, (F.endpoints_mem h).2⟩⟩
  refl := by
    rintro x ⟨hx, v, hv, h⟩
    exact ⟨hx, hx, v, hv, v, hv, F.refl h⟩
  symm := by
    rintro x y ⟨hx, hy, v, hv, w, hw, h⟩
    exact ⟨hy, hx, w, hw, v, hv, F.symm h⟩
  trans := by
    rintro x y z ⟨hx, _, v, hv, w, hw, hab⟩ ⟨_, hz, u, hu, t, ht, hcd⟩
    have hBridge := hSep (F.endpoints_mem hab).2 (F.endpoints_mem hcd).1
      (moveRel_stackedTestLabels V σ hw hu ⟨1, h₁, one_smul G y⟩)
    exact ⟨hx, hz, v, hv, t, ht, F.trans hab (F.trans hBridge hcd)⟩
  finite_class := by
    intro x
    let D (v w : (V : Set Γ)) :=
      (fun y => σ w.val • y) ⁻¹' {z | F.rel (σ v.val • x) z}
    have hD (v w : (V : Set Γ)) : (D v w).Finite :=
      (F.finite_class _).preimage (MulAction.injective (σ w.val)).injOn
    apply (finite_iUnion fun v => finite_iUnion fun w => hD v w).subset
    rintro y ⟨_, _, v, hv, w, hw, h⟩
    exact mem_iUnion.mpr ⟨⟨v, hv⟩, mem_iUnion.mpr ⟨⟨w, hw⟩, h⟩⟩
  within_orbit := by
    rintro x y ⟨_, _, v, hv, w, hw, h⟩
    exact moveRel_subset (subset_univ _) x y
      (moveRel_pulledLabels V σ hv hw (F.within_orbit h))

theorem pullbackFinite_separated (U : Set X) (hU : MeasurableSet U)
    (V : Finset Γ) (σ : Γ → G) (S₀ : Set G) (h₁ : 1 ∈ S₀)
    (F : CellFamily G X) (hSep : F.Separated (moveRel (stackedTestLabels V σ S₀))) :
    (pullbackFinite U hU V σ S₀ h₁ F hSep).Separated (moveRel S₀) := by
  rintro x y ⟨hx, v, hv, hX⟩ ⟨hy, w, hw, hY⟩ hxy
  exact ⟨hx, hy, v, hv, w, hw, hSep hX hY (moveRel_stackedTestLabels V σ hv hw hxy)⟩

theorem pullbackFinite_moveRel (U : Set X) (hU : MeasurableSet U)
    (V : Finset Γ) (σ : Γ → G) (S₀ : Set G) (h₁ : 1 ∈ S₀)
    (F : CellFamily G X) (hSep : F.Separated (moveRel (stackedTestLabels V σ S₀)))
    {L : Set G} (hF : F.rel ≤ moveRel L) :
    (pullbackFinite U hU V σ S₀ h₁ F hSep).rel ≤ moveRel (pulledLabels V σ L) := by
  rintro x y ⟨_, _, v, hv, w, hw, h⟩
  exact moveRel_pulledLabels V σ hv hw (hF _ _ h)

theorem pullbackFinite_bounded (U : Set X) (hU : MeasurableSet U)
    (V : Finset Γ) (σ : Γ → G) (S₀ : Set G) (h₁ : 1 ∈ S₀)
    (F : CellFamily G X) (hSep : F.Separated (moveRel (stackedTestLabels V σ S₀)))
    {L₀ : Set G} (hFinite : L₀.Finite) (hF : F.rel ≤ moveRel L₀)
    (L : ProperIntegerLength G) (h : X → ℕ) :
    HasBoundedLabels L h (pulledLabels V σ L₀) (pullbackFinite U hU V σ S₀ h₁ F hSep).rel := by
  classical
  let P := pullbackFinite U hU V σ S₀ h₁ F hSep
  let D := (pulledLabels_finite V σ hFinite).toFinset
  have hLab : P.rel ≤ moveRel (pulledLabels V σ L₀) := pullbackFinite_moveRel U hU V σ S₀ h₁ F hSep hF
  have hLen {x y : X} (hxy : P.rel x y) :
      ∃ g ∈ pulledLabels V σ L₀, g • x = y ∧ L.len g ≤ D.sup L.len := by
    obtain ⟨g, hg, hxy⟩ := hLab x y hxy
    exact ⟨g, hg, hxy, Finset.le_sup ((pulledLabels_finite V σ hFinite).mem_toFinset.mpr hg)⟩
  exact ⟨fun _ => D.sup L.len, monotone_const, fun _ _ hxy => ⟨hLen hxy, hLen (P.symm hxy)⟩⟩

end CellFamily
end MetabelianHyperfinite
