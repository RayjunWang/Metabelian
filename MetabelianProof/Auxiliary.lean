import MetabelianProof.RecursiveTrialLabels

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

open Set

variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
variable [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

/-- A fresh trial for a total finite family. The next depth rows are extended
by singleton cells, and covered edges cannot acquire additional separations. -/
theorem auxiliaryStep (L : ProperIntegerLength G) (h : X → ℕ) (hReg : HeightRegular L h)
    (B : X → X → Prop) (hB : ∀ x, B x x) (hSym : Symmetric B) (hBorel : BorelRel B)
    (H : Subgroup G) (hBL : HasBoundedLabels L h (H : Set G) B)
    {k : ℕ} (R : Fin k → CellFamily G X) (hR : ∀ j, (R j).support = univ)
    (hRL : ∀ j, HasBoundedLabels L h (H : Set G) (R j).rel)
    (k' : ℕ) (F : Fin k → CellFamily G X)
    (hSep : ∀ j, (F j).Separated
      (RelPow (hop B (fun j => rowOfCell (R j))) (2 * (2 * (k' + 1) + 1) + 2)))
    (hFL : ∀ j, HasBoundedLabels L h (H : Set G) (F j).rel) :
    ∃ next : Fin (k' + 1) → CellFamily G X,
      (∀ i, (next i).support = univ) ∧
      (∀ i, HasBoundedLabels L h (H : Set G) (next i).rel) ∧
      ∀ ⦃x y⦄, B x y → (∃ j, x ∈ (F j).support ∨ y ∈ (F j).support) →
        countTrue (fun i => ¬ (next i).rel x y) ≤ countTrue (fun j => ¬ (R j).rel x y) := by
  classical
  let R₀ : Fin k → Row X := fun j => rowOfCell (R j)
  let q := k' + 1
  let r := 2 * q + 1
  have hTotal (j : Fin k) (x : X) : (R₀ j).assigned x :=
    (rowOfCell_assigned (R j) x).mpr (by rw [hR j]; exact mem_univ _)
  have hZ : ∀ z ∈ (univ : Set X), ∀ x, RelPow (hop B R₀) r z x → ∀ j, (R₀ j).assigned x :=
    fun _ _ x _ j => hTotal j x
  let T : Trial B k q := trialOfCells hB hSym r le_rfl R₀ F univ hSep hZ
  let S (i : Fin q) : Row X := (T.output i).append Row.diagonal
  have hDiagB : BorelRel (Row.diagonal : Row X).rel := measurableSet_eq_fun measurable_fst measurable_snd
  have hDiagL : HasBoundedLabels L h (H : Set G) (Row.diagonal : Row X).rel :=
    boundedLabels_eq L h (H : Set G) H.one_mem
  have hSob (i : Fin q) : BorelRel (S i).rel := append_borel
    (trialOfCells_output_borel L h hB hSym r le_rfl R₀ F hSep hZ MeasurableSet.univ
      hBorel (fun j => (R j).measurable_rel) hBL hRL i) hDiagB
  have hW : waveLabels (H : Set G) (H : Set G) r ⊆ (H : Set G) :=
    labelComp_subset_subgroup (labelPow_subset_subgroup Subset.rfl r)
      (labelComp_subset_subgroup Subset.rfl (labelPow_subset_subgroup Subset.rfl r))
  have hSL (i : Fin q) : HasBoundedLabels L h (H : Set G) (S i).rel :=
    (boundedLabels_append L h
      ((trialOfCells_output_labels L h hReg hB hSym r le_rfl R₀ F hSep hZ hBL hRL hFL i).mono_labels hW)
      hDiagL).mono_labels (union_subset Subset.rfl Subset.rfl)
  refine ⟨fun i => cellOfRow L h H (S i) (hSob i) (hSL i), ?_, hSL, ?_⟩
  · intro i
    ext x
    exact ⟨fun _ => mem_univ x, fun _ => ((T.output i).assigned_append Row.diagonal x).mpr
      (Or.inr (Row.diagonal_assigned x))⟩
  · intro x y hxy hCovered
    have inequality (v w : X) (hvw : B v w) (hv : ∃ j, v ∈ (F j).support) :
        countTrue (fun i => ¬ (S i).rel v w) ≤ countTrue (fun j => ¬ (R₀ j).rel v w) := by
      obtain ⟨j,hv⟩ := hv
      have hSeed : ∃ j p, T.W j 0 p v :=
        ⟨j,v,seed_covered R₀ F univ (mem_univ v) hv (hTotal j v)⟩
      have hMono : countTrue (fun i => ¬ (S i).rel v w) ≤ countTrue (fun i => ¬ (T.output i).rel v w) :=
        countTrue_le_of_pick (W := fun i j : Fin q => i = j)
          (fun i hi => ⟨i, fun hrel => hi (Or.inl hrel), rfl⟩)
          (fun _ _ _ hi hj => hi.trans hj.symm)
      exact hMono.trans (T.count_separated_outputs hB hSym hvw hSeed)
    obtain ⟨j,hj | hj⟩ := hCovered
    · exact inequality x y hxy ⟨j,hj⟩
    · have heS : (fun i => ¬ (S i).rel x y) = (fun i => ¬ (S i).rel y x) :=
        funext fun i => propext (not_congr ⟨fun hxy => (S i).symm hxy, fun hyx => (S i).symm hyx⟩)
      have heR : (fun j => ¬ (R₀ j).rel x y) = (fun j => ¬ (R₀ j).rel y x) :=
        funext fun j => propext (not_congr ⟨fun hxy => (R₀ j).symm hxy, fun hyx => (R₀ j).symm hyx⟩)
      change countTrue (fun i => ¬ (S i).rel x y) ≤ countTrue (fun j => ¬ (R₀ j).rel x y)
      rw [heS,heR]
      exact inequality y x (hSym hxy) ⟨j,hj⟩

end MetabelianHyperfinite.Recursive
