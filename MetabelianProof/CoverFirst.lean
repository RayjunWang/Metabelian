import MetabelianProof.CoverSlots
import MetabelianProof.CoverCorrection
import MetabelianProof.PaletteCharts
import MetabelianProof.RecursiveBorel

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set LocalHirschHyperfinite PaletteWord CoverSlots
open scoped Pointwise

variable {G Γ X : Type*} [Group G] [Countable G] [CommGroup Γ] [Countable Γ]
variable [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]
variable [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]

/-- Labels obtained by lifting two chart sites, performing a horizontal move,
and returning to the roots. -/
def chartLabels (V : Finset Γ) (σ : Γ → G) (C : Set G) : Set G :=
  ((σ '' (V : Set Γ))⁻¹ * C) * (σ '' (V : Set Γ))

theorem mem_chartLabels (V : Finset Γ) (σ : Γ → G) {C : Set G} {v w : Γ} {g : G}
    (hv : v ∈ V) (hw : w ∈ V) (hg : g ∈ C) : (σ v)⁻¹*g*σ w ∈ chartLabels V σ C :=
  Set.mul_mem_mul (Set.mul_mem_mul (by simpa only [Set.mem_inv,inv_inv] using mem_image_of_mem σ hv) hg)
    (mem_image_of_mem σ hw)

theorem controlled_chartLabels {A H : Subgroup G} [A.Normal]
    (V : Finset Γ) (σ : Γ → G) (hσ : ∀ v ∈ V, σ v ∈ H) {C : Set G}
    (hC : Controlled A H C) : Controlled A H (chartLabels V σ C) := by
  have hF : Controlled A H (σ '' (V : Set Γ)) := Controlled.of_finite (V.finite_toSet.image σ)
    (by rintro _ ⟨v,hv,rfl⟩; exact hσ v hv)
  exact (hF.inv.mul hC).mul hF

open ChartModel in
/-- A chart rule with a normalized site yields the first cover on the
surviving roots. Slot equivalence suffices once the normalized sites agree
under every move whose endpoints get the same color. -/
theorem exists_firstCells (L : ProperIntegerLength G) (h : X → ℕ)
    (U : Set X) (hU : MeasurableSet U) (V : Finset Γ) (σ : Γ → G)
    (F : Finset G) (π : G → Γ) (hF : ∀ g ∈ F, g⁻¹ ∈ F) (hπ : ∀ g ∈ F, π g⁻¹ = (π g)⁻¹)
    (D : BorelNear X) (W : Set X) (a b : ℕ) (C : Set G) (β : ℕ)
    (hMaps : MapsTo (associated σ) (domain U V) W)
    (hstep : ∀ ⦃x : X⦄ ⦃v : Γ⦄ ⦃g : G⦄, x ∈ U → g • x ∈ U → v ∈ V →
      v * (π g)⁻¹ ∈ V → g ∈ F → D.near a (σ v • x) (σ (v * (π g)⁻¹) • (g • x)))
    (hD : D.boundComp W a b)
    (hLabels : ∀ ⦃x y : X⦄, D.near b x y → ∃ g ∈ C, g • x = y ∧ L.len g ≤ β)
    {K : Finset Γ} {d : ℕ} (r : Rules (fun _ : Layer Γ => 0) K d)
    (hK : (1 : Γ) ∈ K) (hFK : ∀ g ∈ F, π g ∈ K) (hV : r.V ⊆ V)
    {p : Layer Γ → ℕ} (q : X → Raw p) (hq : ∀ j v, Measurable (fun x => q x j v))
    (hp : ∀ j ∈ r.activeLayers, (symmetrizeLayer j).card + 1 ≤ p j)
    (hProper : ∀ x ∈ U, ∀ j ∈ r.activeLayers,
      FiniteNeighborColoring.ProperOn (layerEdge (symmetrizeLayer j)) (V : Set Γ) (q x j))
    (hDomain : ∀ j, r.readSites p K j ⊆ V)
    (hLink : ∀ ⦃x : X⦄ ⦃g : G⦄, x ∈ U → g • x ∈ U → g ∈ F →
      ∀ (j : Layer Γ) (v : Γ), v ∈ V → v * π g ∈ V → q x j (v * π g) = q (g • x) j v) :
    ∃ cells : Fin (d+1) → CellFamily G X,
      (∀ i, (cells i).support ⊆ U ∧ (cells i).Separated (moveRel (F : Set G)) ∧
        HasBoundedLabels L h (chartLabels V σ C) (cells i).rel) ∧
      ∀ x ∈ U, ∃ i, x ∈ (cells i).support := by
  classical
  let N := CoverSlots.near F π hF hπ (X := X)
  let val (x : X) := r.evaluateRaw (q x)
  let site (x : X) : X × Γ := (x,(val x).2)
  have hVal : Measurable val := r.evaluateRaw_measurable hq
  have hSite : Measurable site := measurable_id.prodMk hVal.snd
  have hDom {x : X} (hx : x ∈ U) : site x ∈ domain U V :=
    ⟨hx,hV (r.evaluateRaw_normalizer_mem hK _ (q x) hp (hProper x hx) (fun j _ hv => hDomain j hv))⟩
  let R (i : Fin (d+1)) : Recursive.Row X := {
    rel := fun x y => (val x).1 = i ∧ (val y).1 = i ∧ N.comp 1 (domain U V) (site x) (site y)
    symm := by rintro x y ⟨hx,hy,hxy⟩; exact ⟨hy,hx,N.comp_symm hxy⟩
    trans := by
      rintro x y z ⟨hx,_,hxy⟩ ⟨_,hz,hyz⟩
      exact ⟨hx,hz,N.comp_trans hxy hyz⟩ }
  have hR (i : Fin (d+1)) : BorelRel (R i).rel := by
    have hD₀ : MeasurableSet (domain U V) := hU.prod MeasurableSet.of_discrete
    exact ((measurableSet_singleton i).preimage (hVal.fst.comp measurable_fst)).inter
      (((measurableSet_singleton i).preimage (hVal.fst.comp measurable_snd)).inter
        ((N.measurableSet_comp hD₀ 1).preimage ((hSite.comp measurable_fst).prodMk (hSite.comp measurable_snd))))
  have hRmove {x y : X} (hxy : N.comp 1 (domain U V) (site x) (site y)) :
      ∃ g ∈ chartLabels V σ C, g • x = y ∧ L.len g ≤ 2 * V.sup (L.len ∘ σ) + β := by
    obtain ⟨g,hg,he,hlen⟩ := hLabels (comp_associated hMaps hstep hD hxy)
    have hy : (site y).2 ∈ V := (N.comp_end hxy).2
    have hx : (site x).2 ∈ V := (N.comp_start hxy).2
    refine ⟨(σ (site y).2)⁻¹*g*σ (site x).2,mem_chartLabels V σ hy hx hg,?_,?_⟩
    · simp only [mul_smul]
      change (σ (site y).2)⁻¹ • (g • (associated σ (site x))) = y
      rw [he]
      exact inv_smul_smul _ _
    · have h₁ := L.len_mul ((σ (site y).2)⁻¹) g
      have h₂ := L.len_mul ((σ (site y).2)⁻¹*g) (σ (site x).2)
      have h₃ : L.len (σ (site x).2) ≤ V.sup (L.len ∘ σ) := Finset.le_sup (f := L.len ∘ σ) hx
      have h₄ : L.len (σ (site y).2) ≤ V.sup (L.len ∘ σ) := Finset.le_sup (f := L.len ∘ σ) hy
      rw [L.len_inv] at h₁
      omega
  have hRL (i : Fin (d+1)) : HasBoundedLabels L h (chartLabels V σ C) (R i).rel :=
    ⟨fun _ => 2 * V.sup (L.len ∘ σ) + β, monotone_const,
      fun _ _ hxy => ⟨hRmove hxy.2.2,hRmove (N.comp_symm hxy.2.2)⟩⟩
  let cells (i : Fin (d+1)) := Recursive.cellOfRow L h _ (R i) (hR i) (hRL i)
  refine ⟨cells,fun i => ⟨?_,?_,hRL i⟩,?_⟩
  · intro x hx
    exact (N.comp_start (show (R i).rel x x from hx).2.2).1
  · rintro x y hx hy ⟨g,hg,hxy⟩
    have hx' : (R i).rel x x := hx
    have hy' : (R i).rel y y := hy
    have hxU : x ∈ U := (N.comp_start hx'.2.2).1
    have hyU : y ∈ U := (N.comp_start hy'.2.2).1
    have hEq : (val y).2 * π g = (val x).2 := by
      subst y
      apply r.evaluateRaw_equivariant hK _ (q x) (q (g • x)) hp (hProper x hxU)
        (fun j _ hv => hDomain j hv) (hFK g hg) (hFK g hg) _ (hx'.1.trans hy'.1.symm)
      intro addr ha t ht
      have h₁ : t * addr.2 ∈ V := hDomain addr.1 (Finset.mem_mul.mpr
        ⟨t,ht,addr.2,r.mem_shiftSites.mpr ⟨addr.2,ha,1,hK,mul_one _⟩,rfl⟩)
      have h₂ : t * (addr.2 * π g) ∈ V := hDomain addr.1 (Finset.mem_mul.mpr
        ⟨t,ht,addr.2 * π g,r.mem_shiftSites.mpr ⟨addr.2,ha,π g,hFK g hg,rfl⟩,rfl⟩)
      simpa only [mul_assoc] using hLink hxU hyU hg addr.1 (t*addr.2) h₁ (by simpa only [mul_assoc] using h₂)
    refine ⟨hx'.1,hy'.1,N.comp_single (hDom hxU) (hDom hyU) ((near_one_iff F π).mpr ?_)⟩
    refine Or.inr ⟨g,hg,hxy,?_⟩
    change (val x).2 * (π g)⁻¹ = (val y).2
    rw [← hEq,mul_inv_cancel_right]
  · intro x hx
    exact ⟨(val x).1,rfl,rfl,N.comp_refl (hDom hx)⟩

end MetabelianHyperfinite
