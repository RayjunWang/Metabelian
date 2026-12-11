import MetabelianProof.RecursiveBorel

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

open Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

/-- The labels for a composition, allowing the prescribed bounds in both
directions. -/
def labelComp (C D : Set G) : Set G := D * C ∪ C * D

def labelPow (C : Set G) : ℕ → Set G
  | 0 => {1}
  | n + 1 => labelComp (labelPow C n) C

theorem labelComp_subset_subgroup {C D : Set G} {H : Subgroup G}
    (hC : C ⊆ H) (hD : D ⊆ H) : labelComp C D ⊆ H := by
  intro g hg
  rcases hg with hg | hg
  · obtain ⟨d, hd, c, hc, rfl⟩ := Set.mem_mul.mp hg
    exact H.mul_mem (hD hd) (hC hc)
  · obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.mp hg
    exact H.mul_mem (hC hc) (hD hd)

theorem labelPow_subset_subgroup {C : Set G} {H : Subgroup G} (hC : C ⊆ H) (r : ℕ) :
    labelPow C r ⊆ H := by
  induction r with
  | zero => exact Set.singleton_subset_iff.mpr H.one_mem
  | succ r ih => exact labelComp_subset_subgroup ih hC

theorem labels_pow (L : ProperIntegerLength G) (h : X → ℕ) (hReg : HeightRegular L h)
    {C : Set G} {R : X → X → Prop} (hR : HasBoundedLabels L h C R) (r : ℕ) :
    HasBoundedLabels L h (labelPow C r) (RelPow R r) := by
  induction r with
  | zero => exact boundedLabels_eq L h {1} (Set.mem_singleton _)
  | succ r ih => exact ih.comp hR hReg

/-- Labels used by one wave, moving into the initial cell and back out. -/
def waveLabels (H C : Set G) (r : ℕ) : Set G :=
  labelComp (labelPow H r) (labelComp C (labelPow H r))

section Measurable

variable [MeasurableSpace X] [Countable G] [MeasurableConstSMul G X]

theorem trialOfCells_output_borel (L : ProperIntegerLength G) (h : X → ℕ)
    {B : X → X → Prop} (hB : ∀ x, B x x)
    (hSym : ∀ ⦃x y⦄, B x y → B y x) {c q : ℕ} (r : ℕ) (hr : 2 * q + 1 ≤ r)
    (R : Fin c → Row X) (F : Fin c → CellFamily G X) {Z : Set X}
    (hSep : ∀ j, (F j).Separated (RelPow (hop B R) (2 * r + 2)))
    (hZ : ∀ z ∈ Z, ∀ x, RelPow (hop B R) r z x → ∀ j, (R j).assigned x)
    (hMeasZ : MeasurableSet Z) {H : Set G}
    (hMeasB : BorelRel B) (hMeasR : ∀ j, BorelRel (R j).rel)
    (hLabelB : HasBoundedLabels L h H B) (hLabelR : ∀ j, HasBoundedLabels L h H (R j).rel)
    (i : Fin q) : BorelRel ((trialOfCells hB hSym r hr R F Z hSep hZ).output i).rel := by
  apply priorityRow_borel (G := G)
  · exact fun j => (waveCell_borel R F hMeasZ hMeasB hLabelB.withinOrbit hMeasR
      (fun j => (hLabelR j).withinOrbit) j i.val).1
  · exact fun j => (waveCell_borel R F hMeasZ hMeasB hLabelB.withinOrbit hMeasR
      (fun j => (hLabelR j).withinOrbit) j i.val).2

theorem trialOfCells_merged_borel (L : ProperIntegerLength G) (h : X → ℕ)
    {B : X → X → Prop} (hB : ∀ x, B x x)
    (hSym : ∀ ⦃x y⦄, B x y → B y x) {c q : ℕ} (r : ℕ) (hr : 2 * q + 1 ≤ r)
    (R : Fin c → Row X) (F : Fin c → CellFamily G X) {Z : Set X}
    (hSep : ∀ j, (F j).Separated (RelPow (hop B R) (2 * r + 2)))
    (hZ : ∀ z ∈ Z, ∀ x, RelPow (hop B R) r z x → ∀ j, (R j).assigned x)
    (hMeasZ : MeasurableSet Z) {H : Set G}
    (hMeasB : BorelRel B) (hMeasR : ∀ j, BorelRel (R j).rel)
    (hLabelB : HasBoundedLabels L h H B) (hLabelR : ∀ j, HasBoundedLabels L h H (R j).rel)
    (j : Fin c) : BorelRel ((trialOfCells hB hSym r hr R F Z hSep hZ).merged j).rel := by
  have hw := waveCell_borel R F hMeasZ hMeasB hLabelB.withinOrbit hMeasR
    (fun j => (hLabelR j).withinOrbit) j q
  exact merge_borel _ _ (hMeasR j) hw.1 hw.2

omit [Countable G] [MeasurableConstSMul G X] in
theorem trialOfCells_wave_labels (L : ProperIntegerLength G) (h : X → ℕ)
    (hReg : HeightRegular L h)
    {B : X → X → Prop} (hB : ∀ x, B x x)
    (hSym : ∀ ⦃x y⦄, B x y → B y x) {c : ℕ} (r : ℕ)
    (R : Fin c → Row X) (F : Fin c → CellFamily G X) (Z : Set X)
    {H C : Set G} (hLabelB : HasBoundedLabels L h H B)
    (hLabelR : ∀ j, HasBoundedLabels L h H (R j).rel)
    (hLabelF : ∀ j, HasBoundedLabels L h C (F j).rel)
    (j : Fin c) (i : ℕ) (hi : 2 * i + 1 ≤ r) :
    HasBoundedLabels L h (waveLabels H C r)
      (fun x y => ∃ p, wave B (R j) (finSeed F Z j) i p x ∧
        wave B (R j) (finSeed F Z j) i p y) := by
  have hp := labels_pow L h hReg (hop_labels L h hLabelB hLabelR) r
  exact (hp.comp ((hLabelF j).comp hp hReg) hReg).mono_rel
    (fun x y ⟨p, hx, hy⟩ => wave_pair_path hB hSym R F Z hi hx hy)

omit [Countable G] [MeasurableConstSMul G X] in
theorem trialOfCells_output_labels (L : ProperIntegerLength G) (h : X → ℕ)
    (hReg : HeightRegular L h)
    {B : X → X → Prop} (hB : ∀ x, B x x)
    (hSym : ∀ ⦃x y⦄, B x y → B y x) {c q : ℕ} (r : ℕ) (hr : 2 * q + 1 ≤ r)
    (R : Fin c → Row X) (F : Fin c → CellFamily G X) {Z : Set X}
    (hSep : ∀ j, (F j).Separated (RelPow (hop B R) (2 * r + 2)))
    (hZ : ∀ z ∈ Z, ∀ x, RelPow (hop B R) r z x → ∀ j, (R j).assigned x)
    {H C : Set G} (hLabelB : HasBoundedLabels L h H B)
    (hLabelR : ∀ j, HasBoundedLabels L h H (R j).rel)
    (hLabelF : ∀ j, HasBoundedLabels L h C (F j).rel)
    (i : Fin q) :
    HasBoundedLabels L h (waveLabels H C r) ((trialOfCells hB hSym r hr R F Z hSep hZ).output i).rel := by
  classical
  let C₁ := waveLabels H C r
  have hA := HasBoundedLabels.iUnion_finset (L := L) (h := h)
    (Finset.univ : Finset (Fin c)) (fun _ => C₁)
    (fun j x y => ∃ p, wave B (R j) (finSeed F Z j) i.val p x ∧
      wave B (R j) (finSeed F Z j) i.val p y)
    (fun j _ => trialOfCells_wave_labels L h hReg hB hSym r R F Z hLabelB hLabelR hLabelF j _
      (by have := i.isLt; omega))
  have hSub : (⋃ j ∈ (Finset.univ : Finset (Fin c)), (fun _ : Fin c => C₁) j) ⊆ C₁ := by
    simp only [Finset.mem_univ, iUnion_true]
    exact iUnion_subset fun _ => Subset.rfl
  apply (hA.mono_labels hSub).mono_rel
  rintro x y ⟨j, _, _, p, hpx, hpy⟩
  exact ⟨j, Finset.mem_univ _, p, hpx, hpy⟩

omit [Countable G] [MeasurableConstSMul G X] in
theorem trialOfCells_merged_labels (L : ProperIntegerLength G) (h : X → ℕ)
    (hReg : HeightRegular L h)
    {B : X → X → Prop} (hB : ∀ x, B x x)
    (hSym : ∀ ⦃x y⦄, B x y → B y x) {c q : ℕ} (r : ℕ) (hr : 2 * q + 1 ≤ r)
    (R : Fin c → Row X) (F : Fin c → CellFamily G X) {Z : Set X}
    (hSep : ∀ j, (F j).Separated (RelPow (hop B R) (2 * r + 2)))
    (hZ : ∀ z ∈ Z, ∀ x, RelPow (hop B R) r z x → ∀ j, (R j).assigned x)
    {H C : Set G} (hLabelB : HasBoundedLabels L h H B)
    (hLabelR : ∀ j, HasBoundedLabels L h H (R j).rel)
    (hLabelF : ∀ j, HasBoundedLabels L h C (F j).rel)
    (j : Fin c) :
    HasBoundedLabels L h (H ∪ waveLabels H C r)
      ((trialOfCells hB hSym r hr R F Z hSep hZ).merged j).rel :=
  (hLabelR j).union
    (trialOfCells_wave_labels L h hReg hB hSym r R F Z hLabelB hLabelR hLabelF j q hr)

end Measurable
end MetabelianHyperfinite.Recursive
