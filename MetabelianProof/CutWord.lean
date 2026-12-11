import MetabelianProof.CutNear
import MetabelianProof.CoreRelations
import MetabelianProof.PaletteWords

set_option autoImplicit false

namespace MetabelianHyperfinite

open LocalHirschHyperfinite PaletteWord

variable {G X : Type*} [Group G] [MulAction G X]

theorem isWord_single {B : Finset G} {g : G} (hg : g ∈ B) : IsWord B 1 g :=
  ⟨[g], by simp, by simpa using hg, by simp⟩

theorem isWord_zero {B : Finset G} {g : G} (h : IsWord B 0 g) : g = 1 := by
  obtain ⟨w, hw, _, rfl⟩ := h
  have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
  simp [hnil]

theorem exists_isWord_iff_mem_closure {B : Finset G}
    (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) (g : G) :
    (∃ r, IsWord B r g) ↔ g ∈ Subgroup.closure (B : Set G) := by
  constructor
  · rintro ⟨r, hr⟩
    exact word_mem_subgroup _ (fun _ hg => Subgroup.subset_closure hg) hr
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact ⟨1, isWord_single hg⟩
    | one => exact ⟨0, word_one B 0⟩
    | mul a b ha hb h₁ h₂ =>
      obtain ⟨r, hr⟩ := h₁
      obtain ⟨s, hs⟩ := h₂
      exact ⟨r + s, word_mul hr hs⟩
    | inv a ha h =>
      obtain ⟨r, hr⟩ := h
      exact ⟨r, word_inv hInv hr⟩

variable [Countable G] [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

/-- The extended word metric in an arbitrary action, allowing stabilizers. -/
noncomputable def wordNear (B : Finset G) (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) :
    BorelNear X where
  near r x y := moveRel (ball B r : Set G) x y
  refl r x := ⟨1, (mem_ball _ _ _).mpr (word_one B r), one_smul G x⟩
  symm r := by
    rintro x y ⟨g, hg, rfl⟩
    exact ⟨g⁻¹, (mem_ball _ _ _).mpr (word_inv hInv ((mem_ball _ _ _).mp hg)),
      inv_smul_smul g x⟩
  mono hrs := by
    rintro x y ⟨g, hg, rfl⟩
    exact ⟨g, (mem_ball _ _ _).mpr (word_mono (fun _ h => h) hrs
      ((mem_ball _ _ _).mp hg)), rfl⟩
  triangle := by
    rintro r s x y z ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    have hWord := word_mul ((mem_ball _ _ _).mp hh) ((mem_ball _ _ _).mp hg)
    rw [Nat.add_comm] at hWord
    exact ⟨h * g, (mem_ball _ _ _).mpr hWord, mul_smul h g x⟩
  zero := by
    rintro x y ⟨g, hg, rfl⟩
    rw [isWord_zero ((mem_ball _ _ _).mp hg), one_smul]
  borel r := moveRel_measurable _
  moves i x := Classical.choose (exists_surjective_nat G) i • x
  measurable_moves i := measurable_const_smul _
  moves_cover := by
    rintro r x y ⟨g, hg, rfl⟩
    obtain ⟨i, hi⟩ := Classical.choose_spec (exists_surjective_nat G) g
    exact ⟨i, by rw [hi]⟩
  uniformly_finite := by
    classical
    intro r
    refine ⟨(ball B r).card, fun x => ⟨(ball B r).image (· • x), Finset.card_image_le, ?_⟩⟩
    rintro y ⟨g, hg, rfl⟩
    exact Finset.mem_image.mpr ⟨g, hg, rfl⟩

@[simp] theorem wordNear_near_iff {B : Finset G} {hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B}
    {r : ℕ} {x y : X} :
    (wordNear B hInv).near r x y ↔ ∃ g, IsWord B r g ∧ g • x = y := by
  simp only [wordNear, moveRel, Finset.mem_coe, mem_ball]

theorem wordNear_mono_generators {B C : Finset G} {hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B}
    {hC : ∀ ⦃g⦄, g ∈ C → g⁻¹ ∈ C} (hBC : B ⊆ C) {r : ℕ} {x y : X} :
    (wordNear B hB).near r x y → (wordNear C hC).near r x y := by
  simp only [wordNear_near_iff]
  exact fun ⟨g, hg, hxy⟩ => ⟨g, word_mono hBC le_rfl hg, hxy⟩

end MetabelianHyperfinite
