import MetabelianProof.CutFiniteNeighbors
import MetabelianProof.CutPacking
import MetabelianProof.PaletteCenters

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set LocalHirschHyperfinite PaletteWord

variable {H X : Type*} [CommGroup H] [Countable H] [MulAction H X]
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul H X]

def centerPaletteSize (B : Finset H) : ℕ := (12 * max 1 B.card + 1) ^ B.card + 1

/-- Borel nets can be scheduled with a fixed palette, uniformly as the
radius of the net increases. -/
theorem exists_scheduled_centers (B : Finset H)
    (hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) (N : ℕ) :
    ∃ Z : Set X, ∃ q : X → Fin (centerPaletteSize B),
      MeasurableSet Z ∧ Measurable q ∧
      (∀ x, ∃ z ∈ Z, (wordNear (X := X) B hB).near N x z) ∧
      ∀ z ∈ Z, ∀ z' ∈ Z, q z = q z' → (wordNear (X := X) B hB).near (6 * N) z z' → z = z' := by
  classical
  let P := wordNear (X := X) B hB
  have hOne : (1 : H) ∈ ball B N := (mem_ball _ _ _).mpr (word_one B N)
  have hInv (g : H) (hg : g ∈ ball B N) : g⁻¹ ∈ ball B N :=
    (mem_ball _ _ _).mpr (word_inv hB ((mem_ball _ _ _).mp hg))
  obtain ⟨c, hc, hMove, hSep⟩ := exists_measurable_move_centers (X := X) (ball B N) hOne hInv
  let Z : Set X := {x | c x = x}
  have hZ : MeasurableSet Z := measurableSet_eq_fun hc measurable_id
  have hCover (x : X) : ∃ z ∈ Z, P.near N x z := by
    have hh : P.near N x (c x) := hMove x
    exact ⟨c x, (hSep _ _ (hMove (c x))).symm, hh⟩
  have hZS (z : X) (hz : z ∈ Z) (z' : X) (hz' : z' ∈ Z) (h : P.near N z z') : z = z' := by
    change c z = z at hz
    change c z' = z' at hz'
    have h' : P.near N (c z) (c z') := by rwa [hz, hz']
    exact hz.symm.trans ((hSep z z' h').trans hz')
  let R (x y : X) := x ∈ Z ∧ y ∈ Z ∧ P.near (6 * N) x y
  have hR : BorelRel R :=
    (hZ.preimage measurable_fst).inter ((hZ.preimage measurable_snd).inter (P.borel _))
  let U := ball B (6 * N)
  let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let f (i : Fin U.card) (x : X) := (e i).val • x
  have hf (i : Fin U.card) : Measurable (f i) := measurable_const_smul _
  have hEnum (x y : X) (hxy : R x y) : ∃ i, f i x = y := by
    obtain ⟨g, hg, he⟩ := hxy.2.2
    refine ⟨e.symm ⟨g, hg⟩, ?_⟩
    change (e (e.symm ⟨g, hg⟩)).val • x = y
    rwa [e.apply_symm_apply]
  let d := (12 * max 1 B.card + 1) ^ B.card
  have hD (x : X) : ∃ V : Finset X, V.card ≤ d ∧ ∀ y, R x y → y ∈ V := by
    let V := (U.image (· • x)).filter (· ∈ Z)
    have hV (y : X) (h : y ∈ V) : P.near (6 * N) x y := by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      exact ⟨g, hg, rfl⟩
    have hS (y : X) (hy : y ∈ V) (z : X) (hz : z ∈ V) (h : P.near N y z) : y = z :=
      hZS y (Finset.mem_filter.mp hy).2 z (Finset.mem_filter.mp hz).2 h
    refine ⟨V, word_packing hB N x V hV hS, ?_⟩
    rintro y ⟨_, hyZ, hy⟩
    obtain ⟨g, hg, rfl⟩ := hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hg, hyZ⟩
  obtain ⟨q, hq, hProp⟩ := exists_color_of_bounded_degree hR
    (fun _ _ h => ⟨h.2.1, h.1, P.symm _ h.2.2⟩) f hf hEnum hD
  refine ⟨Z, q, hZ, hq, hCover, ?_⟩
  intro z hz z' hz' he hnear
  by_contra hn
  exact hProp _ _ hn ⟨hz, hz', hnear⟩ he

end MetabelianHyperfinite.Cut
