import MetabelianProof.RecursiveScan
import MetabelianProof.Auxiliary

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MetabelianHyperfinite.Recursive

open Set

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)] [MulAction G X]
  [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

variable (Q : QuotientStages G A) (L : ProperIntegerLength G)

/-- The label envelopes and root plans are fixed before executing any block. -/
structure Planning (firstCount : ℕ → ℕ) (m : ℕ) where
  env : Envelope Q L
  root : NodePlan (X := X) Q L firstCount m m env {1}

noncomputable def planning {firstCount : ℕ → ℕ}
    (cover : StageCoverBound G X A Q L firstCount) : (m : ℕ) → Planning (X := X) Q L firstCount m
  | 0 =>
    ⟨Envelope.initial Q L, Classical.choice (nodePlan_exists Q L cover 0 0 le_rfl
      (Envelope.initial Q L) {1} (Controlled.of_finite (finite_singleton _)
        (singleton_subset_iff.mpr ((Q.ambient 1).one_mem))))⟩
  | m + 1 =>
    let E := (planning cover m).root.envOut
    ⟨E, Classical.choice (nodePlan_exists Q L cover (m + 1) (m + 1) le_rfl
      E {1} (Controlled.of_finite (finite_singleton _)
        (singleton_subset_iff.mpr ((Q.ambient (m + 2)).one_mem))))⟩

/-- Mutable rows and auxiliary input to the block with number `m`. -/
structure BlockInput {firstCount : ℕ → ℕ} {m : ℕ}
    (plan : Planning (X := X) Q L firstCount m) where
  rows : StageRows X (counts firstCount)
  aux : Fin plan.root.k → CellFamily G X
  invariant : rows.Invariant (levelRel Q L)
  annotated : rows.Annotated L (Q.height L (m + 1)) plan.env.label
  aux_total : ∀ j, (aux j).support = univ
  aux_labels : ∀ j, HasBoundedLabels L (Q.height L (m + 1))
    (Q.ambient (m + 1) : Set G) (aux j).rel

/-- A checked execution has both the next input and the depth-zero auxiliary row. -/
structure BlockExecution {firstCount : ℕ → ℕ} {m : ℕ}
    (plan : Planning (X := X) Q L firstCount m)
    (nextPlan : Planning (X := X) Q L firstCount (m + 1))
    (input : BlockInput Q L plan) where
  next : BlockInput Q L nextPlan
  reply : Fin plan.root.k → CellFamily G X
  zero : CellFamily G X
  zero_total : zero.support = univ
  progress : StageRows.Progress m input.rows next.rows
  coverage : ∀ n ≤ m, ∀ x, goodOrigin Q L n m x →
    (∀ i, (next.rows.out n i).assigned x) ∨ Covered reply x
  charge : ∀ ⦃x y⦄, levelRel Q L m x y → (Covered reply x ∨ Covered reply y) → by
    classical exact countTrue (fun j => ¬ (next.aux j).rel x y) +
      (if ¬ zero.rel x y then 1 else 0) ≤ countTrue (fun j => ¬ (input.aux j).rel x y)

theorem blockExecution_exists {firstCount : ℕ → ℕ} {m : ℕ}
    (plan : Planning (X := X) Q L firstCount m)
    (nextPlan : Planning (X := X) Q L firstCount (m + 1))
    (hPlan : nextPlan.env = plan.root.envOut) (input : BlockInput Q L plan) :
    Nonempty (BlockExecution Q L plan nextPlan input) := by
  classical
  let H := Q.ambient (m + 1)
  let h := Q.height L (m + 1) (X := X)
  let B := levelRel Q L m (X := X)
  let R := fun j => rowOfCell (input.aux j)
  let r := 2 * (nextPlan.root.k + 1) + 1
  let S := RelPow (hop B R) (2 * r + 2)
  have hReg := Q.height_regular (X := X) L (m + 1)
  have hB : ∀ x, B x x := levelRel_refl Q L m
  have hBS : ∀ ⦃x y⦄, B x y → B y x := fun ⦃_ _⦄ => levelRel_symm Q L m
  have hBB : BorelRel B := levelRel_borel Q L m
  have hBL : HasBoundedLabels L h (H : Set G) B :=
    (levelRel_bounded Q L plan.env h m).mono_labels (plan.env.subset_ambient m)
  have hRL : ∀ j, HasBoundedLabels L h (H : Set G) (R j).rel := input.aux_labels
  have hHL := hop_labels L h hBL hRL
  have hPow := RelPow.borel (hop_borel (R := R) hBB (fun j => (input.aux j).measurable_rel))
    hHL.withinOrbit (2 * r + 2)
  have hS : IsTest (G := G) S :=
    ⟨pow_refl (hop_refl hB R) _, fun _ _ => pow_reverse (hop_symm hBS R),
      hPow.1, fun x y hxy => hPow.2 x y hxy⟩
  have hSL : HasBoundedLabels L h (H : Set G) S :=
    (labels_pow L h hReg hHL (2 * r + 2)).mono_labels
      (labelPow_subset_subgroup Subset.rfl _)
  obtain ⟨t, F, hI, hA, hProg, hF, hCover⟩ := plan.root.run input.rows Eq S
    input.invariant input.annotated (boundedLabels_eq L h {1} (mem_singleton _)) hS hSL
  obtain ⟨next, hNext, hNextL, hDebt⟩ := auxiliaryStep L h hReg B hB hBS hBB H hBL
    input.aux input.aux_total input.aux_labels nextPlan.root.k F
      (fun i => (hF i).1) (fun i => (hF i).2)
  have hHeight := Q.height_mono (X := X) L (show m + 1 ≤ (m + 1) + 1 by omega)
  have hAmbient := Q.ambient_mono (show m + 1 ≤ (m + 1) + 1 by omega)
  have hAnn : t.Annotated L (Q.height L (m + 1 + 1)) nextPlan.env.label := by
    rw [hPlan]
    exact hA.mono_height hHeight
  let inp : BlockInput Q L nextPlan := {
    rows := t
    aux := fun j => next j.succ
    invariant := hI
    annotated := hAnn
    aux_total := fun j => hNext j.succ
    aux_labels := fun j => ((hNextL j.succ).mono_height hHeight).mono_labels hAmbient }
  refine ⟨⟨inp, F, next 0, hNext 0, hProg, ?_, ?_⟩⟩
  · exact fun n hn x hx => hCover n hn x ⟨x, rfl, hx⟩
  · intro x y hxy hc
    have hd := hDebt hxy (by
      rcases hc with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨j, Or.inl hj⟩
      · exact ⟨j, Or.inr hj⟩)
    have he := countTrue_fin_succ (fun i => ¬ (next i).rel x y)
    rw [he] at hd
    change countTrue (fun j : Fin nextPlan.root.k => ¬ (next j.succ).rel x y) +
      (if ¬ (next 0).rel x y then 1 else 0) ≤ _
    by_cases hb : (next 0).rel x y
    · simpa [Function.comp_def, hb] using hd
    · simpa [Function.comp_def, hb, Nat.add_comm] using hd

noncomputable def initialBlock {firstCount : ℕ → ℕ}
    (cover : StageCoverBound G X A Q L firstCount) : BlockInput Q L (planning Q L cover 0) := by
  let plan := planning Q L cover 0
  let h := Q.height L 1 (X := X)
  let H := (Q.ambient 1 : Set G)
  have hEB : BorelRel (Eq : X → X → Prop) := measurableSet_eq_fun measurable_fst measurable_snd
  have hEL : HasBoundedLabels L h H Eq := boundedLabels_eq L h H ((Q.ambient 1).one_mem)
  let F := cellOfRow L h H Row.diagonal hEB hEL
  exact {
    rows := StageRows.initialized
    aux := fun _ => F
    invariant := StageRows.initialized_invariant _
    annotated := StageRows.initialized_annotated L h plan.env.label (fun n => plan.env.one_mem n)
    aux_total := fun _ => Set.eq_univ_of_forall Row.diagonal_assigned
    aux_labels := fun _ => hEL }

noncomputable def blockInput {firstCount : ℕ → ℕ}
    (cover : StageCoverBound G X A Q L firstCount) :
    (m : ℕ) → BlockInput Q L (planning Q L cover m)
  | 0 => initialBlock Q L cover
  | m + 1 =>
    (Classical.choice (blockExecution_exists Q L (planning Q L cover m)
      (planning Q L cover (m + 1)) rfl (blockInput cover m))).next

noncomputable def blockExecution {firstCount : ℕ → ℕ}
    (cover : StageCoverBound G X A Q L firstCount) (m : ℕ) :
    BlockExecution Q L (planning Q L cover m) (planning Q L cover (m + 1))
      (blockInput Q L cover m) :=
  Classical.choice (blockExecution_exists Q L (planning Q L cover m)
    (planning Q L cover (m + 1)) rfl (blockInput Q L cover m))

theorem blockExecution_next {firstCount : ℕ → ℕ}
    (cover : StageCoverBound G X A Q L firstCount) (m : ℕ) :
    (blockExecution Q L cover m).next = blockInput Q L cover (m + 1) := rfl

end MetabelianHyperfinite.Recursive
