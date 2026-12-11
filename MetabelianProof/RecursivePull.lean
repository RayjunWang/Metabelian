import MetabelianProof.RecursiveState

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

open Set

variable {X : Type*}

/-- The separation test passed down along a relation of test sites. -/
def childTest (T S : X → X → Prop) (u v : X) : Prop :=
  u = v ∨ RelComp (fun a b => T b a) (RelComp S T) u v

theorem childTest_step {T S : X → X → Prop} {x y u v : X}
    (hx : T x u) (hy : T y v) (hS : S x y) : childTest T S u v :=
  Or.inr ⟨x, hx, y, hS, hy⟩

/-- Pull a cell family back to the points that reach it at a test site. -/
def pullRow (T S : X → X → Prop) (F : Row X) (hReflexive : ∀ x, S x x)
    (hSep : ∀ ⦃x y⦄, F.assigned x → F.assigned y → childTest T S x y → F.rel x y) : Row X where
  rel := RelComp T (RelComp F.rel (fun a b => T b a))
  symm := by
    rintro x y ⟨u, hxu, v, huv, hyv⟩
    exact ⟨v, hyv, u, F.symm huv, hxu⟩
  trans := by
    rintro x y z ⟨u, hxu, v, huv, hyv⟩ ⟨w, hyw, t, hwt, hzt⟩
    have hvw : F.rel v w := hSep (F.right_assigned huv) (F.left_assigned hwt)
      (childTest_step hyv hyw (hReflexive y))
    exact ⟨u, hxu, t, F.trans huv (F.trans hvw hwt), hzt⟩

theorem pullRow_assigned (T S : X → X → Prop) (F : Row X) (hReflexive : ∀ x, S x x)
    (hSep : ∀ ⦃x y⦄, F.assigned x → F.assigned y → childTest T S x y → F.rel x y)
    (x : X) : (pullRow T S F hReflexive hSep).assigned x ↔ ∃ y, T x y ∧ F.assigned y := by
  constructor
  · rintro ⟨u, hu, v, huv, _⟩
    exact ⟨u, hu, F.left_assigned huv⟩
  · rintro ⟨u, hu, huu⟩
    exact ⟨u, hu, u, huu, hu⟩

theorem pullRow_separated (T S : X → X → Prop) (F : Row X) (hReflexive : ∀ x, S x x)
    (hSep : ∀ ⦃x y⦄, F.assigned x → F.assigned y → childTest T S x y → F.rel x y)
    {x y : X} (hx : (pullRow T S F hReflexive hSep).assigned x)
    (hy : (pullRow T S F hReflexive hSep).assigned y) (hxy : S x y) :
    (pullRow T S F hReflexive hSep).rel x y := by
  obtain ⟨u, hu, hFu⟩ := (pullRow_assigned T S F hReflexive hSep x).mp hx
  obtain ⟨v, hv, hFv⟩ := (pullRow_assigned T S F hReflexive hSep y).mp hy
  exact ⟨u, hu, v, hSep hFu hFv (childTest_step hu hv hxy), hv⟩

variable {G : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [MeasurableEq X]

theorem childTest_isTest {T S : X → X → Prop}
    (hT : BorelRel T) (hTo : T ≤ (MulAction.orbitRel G X).r)
    (hS : IsTest (G := G) S) : IsTest (G := G) (childTest T S) := by
  have hRev : (fun x y => T y x) ≤ (MulAction.orbitRel G X).r :=
    fun x y h => (MulAction.orbitRel G X).iseqv.symm (hTo y x h)
  have hSo : S ≤ (MulAction.orbitRel G X).r := fun _ _ h => hS.2.2.2 h
  refine ⟨fun x => Or.inl rfl, ?_, ?_, ?_⟩
  · rintro u v (he | ⟨x, hxu, y, hxy, hyv⟩)
    · exact Or.inl he.symm
    · exact childTest_step hyv hxu (hS.2.1 hxy)
  · have hEq : BorelRel (Eq : X → X → Prop) := measurableSet_eq_fun measurable_fst measurable_snd
    have hSb : BorelRel S := hS.2.2.1
    exact hEq.or (hT.inv.comp (hSb.comp hT hSo) hRev)
  · intro u v hh
    rcases hh with he | h
    · exact he ▸ (MulAction.orbitRel G X).iseqv.refl u
    · exact RelComp.withinOrbit hRev (RelComp.withinOrbit hSo hTo) u v h

omit [Countable G] [MeasurableConstSMul G X] [MeasurableEq X] [MeasurableSpace X] in
theorem childTest_labels (L : ProperIntegerLength G) (h : X → ℕ) (hReg : HeightRegular L h)
    {H : Subgroup G} {T S : X → X → Prop}
    (hT : HasBoundedLabels L h (H : Set G) T) (hS : HasBoundedLabels L h (H : Set G) S) :
    HasBoundedLabels L h (H : Set G) (childTest T S) := by
  have h₁ := ((hS.comp hT hReg).mono_labels (labelComp_subset_subgroup
    (H := H) (Subset.rfl) (Subset.rfl)))
  have h₂ := ((hT.inv.comp h₁ hReg).mono_labels (labelComp_subset_subgroup
    (H := H) (Subset.rfl) (Subset.rfl)))
  exact ((boundedLabels_eq L h (H : Set G) H.one_mem).union h₂).mono_labels (by simp)

omit [MeasurableEq X] in
theorem pullRow_borel {T S : X → X → Prop} (F : Row X) (hReflexive : ∀ x, S x x)
    (hSep : ∀ ⦃x y⦄, F.assigned x → F.assigned y → childTest T S x y → F.rel x y)
    (hF : BorelRel F.rel) (hT : BorelRel T) (hTo : T ≤ (MulAction.orbitRel G X).r)
    (hFo : F.rel ≤ (MulAction.orbitRel G X).r) :
    BorelRel (pullRow T S F hReflexive hSep).rel :=
  hT.comp (hF.comp hT.inv hFo) hTo

omit [Countable G] [MeasurableConstSMul G X] [MeasurableEq X] [MeasurableSpace X] in
theorem pullRow_labels (L : ProperIntegerLength G) (h : X → ℕ) (hReg : HeightRegular L h)
    {H : Subgroup G} {T S : X → X → Prop} (F : Row X) (hReflexive : ∀ x, S x x)
    (hSep : ∀ ⦃x y⦄, F.assigned x → F.assigned y → childTest T S x y → F.rel x y)
    (hF : HasBoundedLabels L h (H : Set G) F.rel) (hT : HasBoundedLabels L h (H : Set G) T) :
    HasBoundedLabels L h (H : Set G) (pullRow T S F hReflexive hSep).rel := by
  have h₁ := ((hF.comp hT.inv hReg).mono_labels (labelComp_subset_subgroup
    (H := H) Subset.rfl Subset.rfl))
  exact ((hT.comp h₁ hReg).mono_labels (labelComp_subset_subgroup
    (H := H) Subset.rfl Subset.rfl))

omit [MeasurableEq X] in
/-- Pull back an auxiliary cell family along the recorded test sites. -/
def pullCell (L : ProperIntegerLength G) (h : X → ℕ) (hReg : HeightRegular L h)
    {H : Subgroup G} {T S : X → X → Prop} (F : CellFamily G X)
    (hReflexive : ∀ x, S x x) (hSep : F.Separated (childTest T S))
    (hF : HasBoundedLabels L h (H : Set G) F.rel) (hT : HasBoundedLabels L h (H : Set G) T)
    (hTb : BorelRel T) : CellFamily G X := by
  let sep : ∀ ⦃x y⦄, (rowOfCell F).assigned x → (rowOfCell F).assigned y →
      childTest T S x y → (rowOfCell F).rel x y :=
    fun ⦃x y⦄ hx hy ht => hSep ((rowOfCell_assigned F x).mp hx) ((rowOfCell_assigned F y).mp hy) ht
  let R := pullRow T S (rowOfCell F) hReflexive sep
  exact cellOfRow L h (H : Set G) R
    (pullRow_borel _ _ _ F.measurable_rel hTb hT.withinOrbit F.withinOrbit)
    (pullRow_labels L h hReg _ _ _ hF hT)

omit [MeasurableEq X] in
theorem pullCell_spec (L : ProperIntegerLength G) (h : X → ℕ) (hReg : HeightRegular L h)
    {H : Subgroup G} {T S : X → X → Prop} (F : CellFamily G X)
    (hReflexive : ∀ x, S x x) (hSep : F.Separated (childTest T S))
    (hF : HasBoundedLabels L h (H : Set G) F.rel) (hT : HasBoundedLabels L h (H : Set G) T)
    (hTb : BorelRel T) :
    let P := pullCell L h hReg F hReflexive hSep hF hT hTb
    (∀ x, x ∈ P.support ↔ ∃ y, T x y ∧ y ∈ F.support) ∧
      P.Separated S ∧ HasBoundedLabels L h (H : Set G) P.rel := by
  let sep : ∀ ⦃x y⦄, (rowOfCell F).assigned x → (rowOfCell F).assigned y →
      childTest T S x y → (rowOfCell F).rel x y :=
    fun ⦃x y⦄ hx hy ht => hSep ((rowOfCell_assigned F x).mp hx) ((rowOfCell_assigned F y).mp hy) ht
  intro P
  refine ⟨fun x => ?_, ?_, pullRow_labels L h hReg (rowOfCell F) hReflexive sep hF hT⟩
  · exact (pullRow_assigned T S (rowOfCell F) hReflexive sep x).trans (by
      simp only [rowOfCell_assigned])
  · exact @pullRow_separated X T S (rowOfCell F) hReflexive sep

end MetabelianHyperfinite.Recursive
