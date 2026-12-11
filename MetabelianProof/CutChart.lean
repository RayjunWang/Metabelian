import MetabelianProof.CutWord
import MetabelianProof.CutCubes

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord

variable {G X I : Type*} [Group G] [MulAction G X]

/-- An integral coordinate system at a center whose short fixing words vanish. -/
def GoodChart (B : Finset G) (N : ℕ) (φ : G →* Multiplicative (I → ℤ)) (z : X) :
    Prop :=
  ∀ u, IsWord B (10 * N) u → u • z = z → φ u = 1

theorem goodChart_same_coord {B : Finset G} {N : ℕ}
    {φ : G →* Multiplicative (I → ℤ)} {z : X}
    (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B)
    (hz : GoodChart B N φ z) {u v : G} (hu : IsWord B (4 * N) u)
    (hv : IsWord B (4 * N) v) (hEq : u • z = v • z) :
    φ u = φ v := by
  have hfix : (v⁻¹ * u) • z = z := by rw [mul_smul, hEq, inv_smul_smul]
  have hw := word_mono (fun _ h => h) (show 4 * N + 4 * N ≤ 10 * N by omega)
    (word_mul (word_inv hInv hv) hu)
  have hh := hz _ hw hfix
  rw [map_mul, map_inv, inv_mul_eq_one] at hh
  exact hh.symm

/-- The coordinate of a point in the word ball about its center. -/
noncomputable def localCoord (B : Finset G) (N : ℕ) (Z : Set X)
    (φ : X → G →* Multiplicative (I → ℤ)) (z x : X) : I → ℤ := by
  classical
  exact if h : z ∈ Z ∧ ∃ u, IsWord B (4 * N) u ∧ u • z = x then
    (φ z h.2.choose).toAdd else 0

theorem localCoord_eq {B : Finset G} {N : ℕ} {Z : Set X}
    {φ : X → G →* Multiplicative (I → ℤ)}
    (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B)
    {z x : X} (hzZ : z ∈ Z) (hz : GoodChart B N (φ z) z)
    {u : G} (hu : IsWord B (4 * N) u) (he : u • z = x) :
    localCoord B N Z φ z x = (φ z u).toAdd := by
  classical
  have hs : z ∈ Z ∧ ∃ g, IsWord B (4 * N) g ∧ g • z = x := ⟨hzZ, u, hu, he⟩
  rw [localCoord, dif_pos hs]
  congr 1
  exact goodChart_same_coord hInv hz hs.2.choose_spec.1 hu (hs.2.choose_spec.2.trans he.symm)

theorem localCoord_move {B : Finset G} {N : ℕ} {Z : Set X}
    {φ : X → G →* Multiplicative (I → ℤ)}
    (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B)
    {z x y : X} (hzZ : z ∈ Z) (hz : GoodChart B N (φ z) z)
    (hx : ∃ u, IsWord B (4 * N) u ∧ u • z = x)
    (hy : ∃ v, IsWord B (4 * N) v ∧ v • z = y)
    {b : G} (hb : IsWord B (2 * N) b) (hby : b • x = y) :
    localCoord B N Z φ z y - localCoord B N Z φ z x = (φ z b).toAdd := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, hev⟩ := hy
  rw [localCoord_eq hInv hzZ hz hv hev, localCoord_eq hInv hzZ hz hu rfl]
  have hf : (v⁻¹ * (b * u)) • z = z := by rw [mul_smul, mul_smul, hby, ← hev, inv_smul_smul]
  have hw := word_mul (word_inv hInv hv) (word_mul hb hu)
  have hw' := word_mono (fun _ h => h)
    (show 4 * N + (2 * N + 4 * N) ≤ 10 * N by omega) hw
  have hzero := hz _ hw' hf
  simp only [map_mul, map_inv] at hzero
  have hadd := congrArg Multiplicative.toAdd hzero
  change -(φ z v).toAdd + ((φ z b).toAdd + (φ z u).toAdd) = 0 at hadd
  calc
    (φ z v).toAdd - (φ z u).toAdd =
        (φ z b).toAdd - (-(φ z v).toAdd + ((φ z b).toAdd + (φ z u).toAdd)) := by abel
    _ = (φ z b).toAdd := by rw [hadd, sub_zero]

variable [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

theorem measurable_localCoord [Countable G] [MeasurableSpace (I → ℤ)]
    {B : Finset G} {N : ℕ} {Z : Set X} {φ : X → G →* Multiplicative (I → ℤ)}
    (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) (hZ : MeasurableSet Z)
    (hGood : ∀ z ∈ Z, GoodChart B N (φ z) z)
    (hφ : ∀ u : G, Measurable (fun z => (φ z u).toAdd)) :
    Measurable (fun zx : X × X => localCoord B N Z φ zx.1 zx.2) := by
  classical
  let V (u : G) : Set (X × X) :=
    {zx | zx.1 ∈ Z ∧ IsWord B (4 * N) u ∧ u • zx.1 = zx.2}
  have hV (u : G) : MeasurableSet (V u) :=
    (hZ.preimage measurable_fst).inter ((MeasurableSet.const _).inter
      (measurableSet_eq_fun ((measurable_const_smul u).comp measurable_fst) measurable_snd))
  intro U hU
  let V₀ := (⋃ u, V u)ᶜ
  have hV₀ : MeasurableSet V₀ := (MeasurableSet.iUnion hV).compl
  have hEq : (fun zx : X × X => localCoord B N Z φ zx.1 zx.2) ⁻¹' U =
      (V₀ ∩ {zx | (0 : I → ℤ) ∈ U}) ∪ ⋃ u, V u ∩ (fun zx : X × X => (φ zx.1 u).toAdd) ⁻¹' U := by
    ext zx
    change localCoord B N Z φ zx.1 zx.2 ∈ U ↔ _
    by_cases h : zx ∈ ⋃ u, V u
    · obtain ⟨u, hz, hu, hex⟩ := Set.mem_iUnion.mp h
      rw [localCoord_eq hInv hz (hGood _ hz) hu hex]
      constructor
      · intro hq
        exact Or.inr (Set.mem_iUnion.mpr ⟨u, ⟨hz, hu, hex⟩, hq⟩)
      · rintro (⟨hj, _⟩ | hj)
        · exact (hj h).elim
        · obtain ⟨v, ⟨hz', hv, hev⟩, hq⟩ := Set.mem_iUnion.mp hj
          have hh := goodChart_same_coord hInv (hGood _ hz) hv hu (hev.trans hex.symm)
          change (φ zx.1 v).toAdd ∈ U at hq
          simpa only [hh] using hq
    · have hNeg : ¬(zx.1 ∈ Z ∧ ∃ g, IsWord B (4 * N) g ∧ g • zx.1 = zx.2) := by
        rintro ⟨hz, g, hg, he⟩
        exact h (Set.mem_iUnion.mpr ⟨g, hz, hg, he⟩)
      rw [localCoord, dif_neg hNeg]
      constructor
      · exact fun hq => Or.inl ⟨h, hq⟩
      · rintro (⟨_, hq⟩ | hj)
        · exact hq
        · obtain ⟨u, ⟨hu, _⟩⟩ := Set.mem_iUnion.mp hj
          exact (h (Set.mem_iUnion.mpr ⟨u, hu⟩)).elim
  rw [hEq]
  exact (hV₀.inter (MeasurableSet.const _)).union
    (MeasurableSet.iUnion fun u => (hV u).inter (hU.preimage ((hφ u).comp measurable_fst)))

end MetabelianHyperfinite.Cut
