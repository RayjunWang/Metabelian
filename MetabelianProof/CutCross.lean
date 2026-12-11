import MetabelianProof.CutDistances

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord LocalHirschHyperfinite

variable {G X I J : Type*} [Group G] [Countable G] [MulAction G X]
  [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]
  {H D : Subgroup G} {B : Finset D} {C : Finset H}
  {hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B} {hC : ∀ ⦃g⦄, g ∈ C → g⁻¹ ∈ C}

/-- Compare two translated walls using the two center separation conditions
and repair moves for the pairs of labels that preserve an abelian orbit. -/
theorem cross_estimate {N R E : ℕ} {Y Z : Set X}
    {φ : X → H →* Multiplicative (I → ℤ)}
    (s : J → G) (e : J → D →* H) (good : J → J → Prop)
    (hWord : ∀ j d, d ∈ B → e j d ∈ C)
    (hConj : ∀ j (d : D), ((e j d : H) : G) = s j * (d : G) * (s j)⁻¹)
    (hRepair : ∀ i j, good i j → ∀ x ∈ Y,
      ∃ b : H, IsWord C 1 b ∧ b • x = (s j * (s i)⁻¹) • x)
    (hSep : ∀ z ∈ Z, ∀ z' ∈ Z, (wordNear (X := X) C hC).near (6 * N) z z' → z = z')
    (hCrossSep : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ i j, ¬good i j →
      ∀ u v : H, IsWord C (3 * N) u → IsWord C (3 * N) v →
      ((v : G) * (s j * (s i)⁻¹) * (u : G)) • z ≠ z')
    (hGood : ∀ z ∈ Z, GoodChart C N (φ z) z)
    (hForward : ∀ z ∈ Z, ∀ u, IsWord C (R + 1) u → ∀ k, |(φ z u).toAdd k| ≤ (E : ℤ))
    (hSmall : R + 1 ≤ N)
    {i j : J} {x y z z' : X} (hz : z ∈ Z) (hz' : z' ∈ Z)
    (hx : s i • x ∈ (wordNear (X := X) C hC).ball z (2 * N))
    (hy : s j • y ∈ (wordNear (X := X) C hC).ball z' (2 * N))
    (hxY : s i • x ∈ Y) (hxy : (wordNear (X := X) B hB).near R x y) :
    z = z' ∧ Close E (localCoord C N Z φ z (s i • x)) (localCoord C N Z φ z' (s j • y)) := by
  obtain ⟨d, hd, rfl⟩ := (wordNear_near_iff (hInv := hB)).mp hxy
  have hConjAct (l : J) (w : X) : e l d • (s l • w) = s l • (d • w) := by
    change ((e l d : H) : G) • ((s l) • w) = s l • ((d : G) • w)
    rw [hConj, ← mul_smul, inv_mul_cancel_right, mul_smul]
  have hBase (w : X) : (s j * (s i)⁻¹) • (s i • w) = s j • w := by
    rw [mul_smul, inv_smul_smul]
  have hGoodPair : good i j := by
    by_contra hBad
    obtain ⟨u, hu, heu⟩ := (wordNear_near_iff (hInv := hC)).mp hx
    obtain ⟨v, hv, hev⟩ := (wordNear_near_iff (hInv := hC)).mp hy
    have hw := word_mul (word_map (e i) (hWord i) hd) hu
    have hw' := word_mono (fun _ h => h) (show R + 2 * N ≤ 3 * N by omega) hw
    have hv' := word_mono (fun _ h => h) (show 2 * N ≤ 3 * N by omega) (word_inv hC hv)
    apply hCrossSep z hz z' hz' i j hBad (e i d * u) v⁻¹ hw' hv'
    change (↑(v⁻¹) * (s j * (s i)⁻¹) * ↑(e i d * u) : G) • z = z'
    rw [mul_smul, mul_smul]
    change v⁻¹ • ((s j * (s i)⁻¹) • ((e i d * u) • z)) = z'
    have hInner : (e i d * u) • z = s i • (d • x) := by rw [mul_smul, heu, hConjAct]
    rw [hInner, hBase, ← hev, inv_smul_smul]
  obtain ⟨b, hb, heb⟩ := hRepair i j hGoodPair _ hxY
  have hStep : (wordNear (X := X) C hC).near (R + 1) (s i • x) (s j • (d • x)) := by
    apply (wordNear_near_iff (hInv := hC)).mpr
    exact ⟨e j d * b, word_mul (word_map (e j) (hWord j) hd) hb,
      by rw [mul_smul, heb, hBase, hConjAct]⟩
  have hDist := (wordNear (X := X) C hC).triangle
    ((wordNear (X := X) C hC).triangle hx hStep) ((wordNear (X := X) C hC).symm _ hy)
  have hEq := hSep _ hz _ hz' ((wordNear (X := X) C hC).mono (by omega) hDist)
  subst z'
  exact ⟨rfl, localCoord_close hz (hGood _ hz) (by omega) (hForward _ hz)
    ((wordNear (X := X) C hC).mono (by omega) hx)
    ((wordNear (X := X) C hC).mono (by omega) hy) hStep⟩

end MetabelianHyperfinite.Cut
