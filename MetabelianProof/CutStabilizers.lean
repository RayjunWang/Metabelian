import MetabelianProof.CutWord
import MetabelianProof.CutRational
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord

variable {H X : Type*} [CommGroup H] [MulAction H X]

/-- The fixing words visible at the current threshold. -/
noncomputable def fixingWords (B : Finset H) (T : ℕ) (x : X) : Finset H := by
  classical
  exact (ball B T).filter (fun g => g • x = x)

theorem mem_fixingWords {B : Finset H} {T : ℕ} {x : X} {g : H} :
    g ∈ fixingWords B T x ↔ IsWord B T g ∧ g • x = x := by
  classical
  simp only [fixingWords, Finset.mem_filter, mem_ball]

theorem fixingWords_subset_ball (B : Finset H) (T : ℕ) (x : X) :
    fixingWords B T x ⊆ ball B T := by
  intro g hg
  exact (mem_ball _ _ _).mpr (mem_fixingWords.mp hg).1

theorem fixingWords_mono (B : Finset H) {T T' : ℕ} (hle : T ≤ T') (x : X) :
    fixingWords B T x ⊆ fixingWords B T' x := by
  intro g hg
  obtain ⟨hw, he⟩ := mem_fixingWords.mp hg
  exact mem_fixingWords.mpr ⟨word_mono (fun _ h => h) hle hw, he⟩

theorem fixingWords_smul (B : Finset H) (T : ℕ) (h : H) (x : X) :
    fixingWords B T (h • x) = fixingWords B T x := by
  ext u
  have he : u • (h • x) = h • (u • x) := by rw [← mul_smul, mul_comm, mul_smul]
  simp only [mem_fixingWords, he, smul_left_cancel_iff]

def visibleStabilizer (B : Finset H) (T : ℕ) (x : X) : Subgroup H :=
  Subgroup.closure (fixingWords B T x : Set H)

theorem visibleStabilizer_le_stabilizer (B : Finset H) (T : ℕ) (x : X) :
    visibleStabilizer B T x ≤ MulAction.stabilizer H x := by
  unfold visibleStabilizer
  apply (Subgroup.closure_le (MulAction.stabilizer H x)).mpr
  exact fun _ hg => (mem_fixingWords.mp hg).2

theorem visibleStabilizer_mono (B : Finset H) {T T' : ℕ} (hTT : T ≤ T') (x : X) :
    visibleStabilizer B T x ≤ visibleStabilizer B T' x :=
  Subgroup.closure_mono (fixingWords_mono B hTT x)

/-- The rational span records the isolator of the currently visible group. -/
noncomputable def stabilizerSpan (B : Finset H) (T : ℕ) (x : X) :
    Submodule ℚ (Rationalized (Additive H)) :=
  Submodule.span ℚ (rationalize (Additive H) '' (visibleStabilizer B T x).toAddSubgroup)

theorem mem_stabilizerSpan_iff {B : Finset H} {T : ℕ} {x : X} {g : H} :
    rationalize (Additive H) (Additive.ofMul g) ∈ stabilizerSpan B T x ↔
      ∃ n : ℕ, 0 < n ∧ g ^ n ∈ visibleStabilizer B T x :=
  rationalize_mem_span_iff (visibleStabilizer B T x).toAddSubgroup (Additive.ofMul g)

theorem stabilizerSpan_mono (B : Finset H) {T T' : ℕ} (hTT : T ≤ T') (x : X) :
    stabilizerSpan B T x ≤ stabilizerSpan B T' x :=
  Submodule.span_mono (Set.image_mono (visibleStabilizer_mono B hTT x))

/-- Every fixing word up to the next threshold is in the current isolator. -/
def WithinIsolator (B : Finset H) (T T' : ℕ) (x : X) : Prop :=
  ∀ g ∈ fixingWords B T' x, rationalize (Additive H) (Additive.ofMul g) ∈
    stabilizerSpan B T x

theorem withinIsolator_smul (B : Finset H) (T T' : ℕ) (h : H) (x : X) :
    WithinIsolator B T T' (h • x) ↔ WithinIsolator B T T' x := by
  have he : visibleStabilizer B T (h • x) = visibleStabilizer B T x := by
    unfold visibleStabilizer
    rw [fixingWords_smul]
  unfold WithinIsolator stabilizerSpan
  rw [fixingWords_smul, he]

theorem stabilizerSpan_lt_of_not_withinIsolator {B : Finset H} {T T' : ℕ} {x : X}
    (hTT : T ≤ T') (h : ¬ WithinIsolator B T T' x) :
    stabilizerSpan B T x < stabilizerSpan B T' x := by
  refine lt_of_le_not_ge (stabilizerSpan_mono B hTT x) ?_
  intro hle
  apply h
  intro g hg
  have hMem : g ∈ visibleStabilizer B T' x := Subgroup.subset_closure hg
  exact hle (Submodule.subset_span ⟨Additive.ofMul g, hMem, rfl⟩)

theorem rank_strict_of_not_withinIsolator [Group.FG H]
    {B : Finset H} {T T' : ℕ} {x : X} (hTT : T ≤ T') (h : ¬ WithinIsolator B T T' x) :
    Module.finrank ℚ (stabilizerSpan B T x) < Module.finrank ℚ (stabilizerSpan B T' x) := by
  haveI : AddGroup.FG (Additive H) := inferInstance
  haveI : Module.Finite ℚ (Rationalized (Additive H)) := finite_rationalized (Additive H)
  exact Submodule.finrank_lt_finrank_of_lt (stabilizerSpan_lt_of_not_withinIsolator hTT h)

variable [Countable H] [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul H X]

theorem measurableSet_mem_fixingWords (B : Finset H) (T : ℕ) (g : H) :
    MeasurableSet {x : X | g ∈ fixingWords B T x} := by
  simp only [mem_fixingWords]
  exact (MeasurableSet.const _).inter (measurableSet_eq_fun (measurable_const_smul g) measurable_id)

theorem measurableSet_fixingWords_eq (B : Finset H) (T : ℕ) (C : Finset H) :
    MeasurableSet {x : X | fixingWords B T x = C} := by
  have he : {x : X | fixingWords B T x = C} =
      ⋂ g : H, {x : X | g ∈ fixingWords B T x ↔ g ∈ C} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    exact Finset.ext_iff
  rw [he]
  apply MeasurableSet.iInter
  intro g
  by_cases hg : g ∈ C
  · simpa [hg] using measurableSet_mem_fixingWords (X := X) B T g
  · have hh := (measurableSet_mem_fixingWords (X := X) B T g).compl
    change MeasurableSet {x : X | g ∉ fixingWords B T x} at hh
    simpa only [hg, iff_false] using hh

theorem measurable_fixingWords (B : Finset H) (T : ℕ) [MeasurableSpace (Finset H)] :
    Measurable (fixingWords B T : X → Finset H) :=
  measurable_to_countable' (measurableSet_fixingWords_eq B T)

theorem measurableSet_withinIsolator (B : Finset H) (T T' : ℕ) :
    MeasurableSet {x : X | WithinIsolator B T T' x} := by
  classical
  let F (CC : Finset H × Finset H) : Prop :=
    ∀ g ∈ CC.2, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ Subgroup.closure (CC.1 : Set H)
  have he : {x : X | WithinIsolator B T T' x} = ⋃ CC : Finset H × Finset H,
      {x : X | fixingWords B T x = CC.1 ∧ fixingWords B T' x = CC.2 ∧ F CC} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨(fixingWords B T x, fixingWords B T' x), rfl, rfl,
        fun g hg => mem_stabilizerSpan_iff.mp (h g hg)⟩
    · rintro ⟨⟨C, C'⟩, hC, hC', h⟩
      simp only at hC hC'
      subst C
      subst C'
      exact fun g hg => mem_stabilizerSpan_iff.mpr (h g hg)
  rw [he]
  exact MeasurableSet.iUnion fun CC => (measurableSet_fixingWords_eq B T CC.1).inter
    ((measurableSet_fixingWords_eq B T' CC.2).inter (MeasurableSet.const _))

end MetabelianHyperfinite.Cut
