import MetabelianProof.CoverPalettePlan
import MetabelianProof.CoverFirst

set_option autoImplicit false
noncomputable section

namespace MetabelianHyperfinite

open Set LocalHirschHyperfinite PaletteWord CoverSlots ChartModel
open scoped Pointwise

variable {G Γ X : Type*} [Group G] [Countable G] [CommGroup Γ] [Countable Γ]
variable [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]
variable [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
variable {A : Subgroup G} [A.Normal]

private theorem bad_after_horizontal {z x : X} (g a : G) (ha : a ∈ A)
    (hax : a • z = x) (hbad : ¬ moveRel (A : Set G) z (g • z)) :
    ¬ moveRel (A : Set G) x (g • x) := by
  rintro ⟨b,hb,hbx⟩
  have han : g*a⁻¹*g⁻¹ ∈ A := (inferInstance : A.Normal).conj_mem _ (A.inv_mem ha) g
  apply hbad
  refine ⟨(g*a⁻¹*g⁻¹)*b*a,A.mul_mem (A.mul_mem han hb) ha,?_⟩
  rw [mul_smul, hax, mul_smul, hbx, ← mul_smul]
  simp [mul_assoc, ← hax, mul_smul]

private def horizontalNear (A : Subgroup G) (L : ProperIntegerLength G) (m : ℕ) : BorelNear X :=
  wordNear (generators A L m) (fun {_} h => generators_inv A L m h)

private theorem label_of_horizontal_near (A : Subgroup G) (L : ProperIntegerLength G)
    (m b : ℕ) {x y : X}
    (hxy : (horizontalNear A L m).near b x y) :
    ∃ g ∈ horizontalSubgroup A L m, g • x = y ∧ L.len g ≤ m*b := by
  obtain ⟨g,hg,he⟩ := wordNear_near_iff.mp hxy
  refine ⟨g,word_mem_subgroup _ (fun _ ht => Subgroup.subset_closure ht) hg,he,?_⟩
  obtain ⟨w,hw,hmem,rfl⟩ := hg
  exact (CoverComparison.len_prod_le L m w fun t ht => ((mem_generators A L m t).mp (hmem t ht)).2).trans
    (Nat.mul_le_mul_left _ hw)

set_option maxHeartbeats 2400000 in
/-- Use the representatives of the surviving slot components as seed
coordinates, then apply the finite chart rule. -/
theorem exists_planned_firstCells (A : Subgroup G) [A.Normal]
    (L : ProperIntegerLength G) (h : X → ℕ)
    (U : Set X) (hU : MeasurableSet U) (σ : Γ → G)
    (F : Finset G) (π : G → Γ) (hF : ∀ g ∈ F, g⁻¹ ∈ F) (hπ : ∀ g ∈ F, π g⁻¹ = (π g)⁻¹)
    {K : Finset Γ} {d : ℕ} (r : Rules (fun _ : Layer Γ => 0) K d)
    (hK : (1 : Γ) ∈ K) (hFK : ∀ g ∈ F, π g ∈ K)
    (slope : ℕ) (P : HorizontalPlan r A L σ slope X)
    (W : Set X) (a b : ℕ)
    (hMaps : MapsTo (associated σ) (domain U (ball r.chartMoves P.R)) W)
    (hstep : ∀ ⦃x : X⦄ ⦃v : Γ⦄ ⦃g : G⦄, x ∈ U → g • x ∈ U →
      v ∈ ball r.chartMoves P.R → v * (π g)⁻¹ ∈ ball r.chartMoves P.R → g ∈ F →
      (horizontalNear A L (slope*(P.R+1))).near a
        (σ v • x) (σ (v * (π g)⁻¹) • (g • x)))
    (hD : (horizontalNear A L (slope*(P.R+1))).boundComp W a b)
    (hSecond : ∀ x ∈ U, ∀ u ∈ r.chartMoves, ∀ v ∈ ball r.chartMoves P.R,
      u*v ∈ ball r.chartMoves P.R →
      (horizontalNear A L (slope*(P.R+1))).near a
        (σ u • (σ v • x)) (σ (u*v) • x))
    (hDistinct : ∀ x ∈ U, ∀ u ∈ r.chartMoves, u ≠ 1 → ∀ v ∈ ball r.chartMoves P.R,
      ¬ moveRel (A : Set G) (σ v • x) (σ u • (σ v • x))) :
    ∃ cells : Fin (d+1) → CellFamily G X,
      (∀ i, (cells i).support ⊆ U ∧ (cells i).Separated (moveRel (F : Set G)) ∧
        HasBoundedLabels L h (chartLabels (ball r.chartMoves P.R) σ
          (horizontalSubgroup A L (slope*(P.R+1)))) (cells i).rel) ∧
      ∀ x ∈ U, ∃ i, x ∈ (cells i).support := by
  classical
  let V := ball r.chartMoves P.R
  let m := slope*(P.R+1)
  let B := generators A L m
  let hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B := fun {_} h => generators_inv A L m h
  let D : BorelNear X := wordNear B hB
  let N := CoverSlots.near F π hF hπ (X := X)
  obtain ⟨rep,hRep,hRepNear,hRepEq⟩ :=
    exists_component_representative (F := F) (π := π) (hF := hF) (hπ := hπ)
      (V := V) (σ := σ) hU hMaps hstep hD
  obtain ⟨c,hc,hSeed⟩ := P.seed (b+a)
  let q (x : X) : Raw (fun _ : Layer Γ => P.p) := fun _ v => c (rep (x,v))
  have hq (j : Layer Γ) (v : Γ) : Measurable (fun x => q x j v) :=
    (hc.comp hRep).comp (measurable_id.prodMk measurable_const)
  have hProper (x : X) (hx : x ∈ U) (j : Layer Γ) (hj : j ∈ r.activeLayers) :
      FiniteNeighborColoring.ProperOn (layerEdge (symmetrizeLayer j)) (V : Set Γ) (q x j) := by
    apply (layerProperOn_iff _ _ _).mpr
    intro u hu hu1 v hv huv
    have huT := r.layer_subset_chartMoves j hj hu
    have hz (v' : Γ) (hv' : v' ∈ V) : ∃ g, IsWord B b g ∧ g • (σ v' • x) = rep (x,v') :=
      wordNear_near_iff.mp (hRepNear (x,v') ⟨hx,hv'⟩)
    obtain ⟨e,he,heq⟩ := hz v hv
    obtain ⟨f,hf,hfq⟩ := hz (u*v) huv
    obtain ⟨p,hp,hpq⟩ := wordNear_near_iff.mp (hSecond x hx u huT v hv huv)
    have heA : e ∈ A := word_mem_subgroup A (fun t ht => ((mem_generators A L m t).mp ht).1) he
    have hbad : ¬ moveRel (A : Set G) (rep (x,v)) (σ u • rep (x,v)) :=
      bad_after_horizontal (σ u) e heA heq (hDistinct x hx u huT hu1 v hv)
    have he' : e⁻¹ ∈ horizontalWordBall A L m (b+a) :=
      (word_horizontal A L m _ _).mp (word_mono (fun _ h => h) (Nat.le_add_right _ _) (word_inv hB he))
    have hf' : f*p ∈ horizontalWordBall A L m (b+a) :=
      (word_horizontal A L m _ _).mp (word_mul hf hp)
    have hEq : (f*p) • (σ u • (e⁻¹ • rep (x,v))) = rep (x,u*v) := by
      rw [← heq,inv_smul_smul,mul_smul,hpq,hfq]
    change c (rep (x,v)) ≠ c (rep (x,u*v))
    rw [← hEq]
    exact hSeed (rep (x,v)) u huT hbad _ he' _ hf'
  have hLink {x : X} {g : G} (hx : x ∈ U) (hy : g • x ∈ U) (hg : g ∈ F)
      (j : Layer Γ) (v : Γ) (hv : v ∈ V) (hvg : v*π g ∈ V) :
      q x j (v*π g) = q (g • x) j v := by
    apply congrArg c
    apply hRepEq
    apply N.comp_single (show (x,v*π g) ∈ domain U V from ⟨hx,hvg⟩)
      (show (g • x,v) ∈ domain U V from ⟨hy,hv⟩)
    exact (near_one_iff F π).mpr (Or.inr ⟨g,hg,rfl,mul_inv_cancel_right _ _⟩)
  exact exists_firstCells L h U hU V σ F π hF hπ D W a b (horizontalSubgroup A L m) (m*b)
    hMaps hstep hD (fun {_ _} hxy => label_of_horizontal_near A L m b hxy) r hK hFK P.ruleSites
    q hq P.p_layer hProper P.readSites (fun {_ _} hx hy hg j v hv hvg => hLink hx hy hg j v hv hvg)

end MetabelianHyperfinite
