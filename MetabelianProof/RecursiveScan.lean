import MetabelianProof.RecursiveLocal

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace MetabelianHyperfinite.Recursive

open Set

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)] [MulAction G X]
  [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

variable (Q : QuotientStages G A) (L : ProperIntegerLength G)

/-- Properties of the returned auxiliary rows shared by each recursive call. -/
def AuxiliaryLabels {k : ℕ} (m : ℕ) (S : X → X → Prop)
    (F : Fin k → CellFamily G X) : Prop :=
  ∀ i, (F i).Separated S ∧
    HasBoundedLabels L (Q.height L (m + 1)) (Q.ambient (m + 1) : Set G) (F i).rel

theorem covered_append {k ℓ : ℕ} {F : Fin k → CellFamily G X} {F' : Fin ℓ → CellFamily G X}
    {x : X} : Covered (Fin.addCases F F') x ↔ Covered F x ∨ Covered F' x := by
  constructor
  · rintro ⟨i, hi⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simpa only [Fin.addCases_left] using hi⟩
    | right i => exact Or.inr ⟨i, by simpa only [Fin.addCases_right] using hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨i.castAdd ℓ, by simpa only [Fin.addCases_left] using hi⟩
    · exact ⟨i.natAdd k, by simpa only [Fin.addCases_right] using hi⟩

theorem AuxiliaryLabels.append {k ℓ m : ℕ} {S : X → X → Prop}
    {F : Fin k → CellFamily G X} {F' : Fin ℓ → CellFamily G X}
    (hF : AuxiliaryLabels Q L m S F) (hF' : AuxiliaryLabels Q L m S F') :
    AuxiliaryLabels Q L m S (Fin.addCases F F') := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [Fin.addCases_left] using hF i
  | right i => simpa only [Fin.addCases_right] using hF' i

/-- A planned recursive call returns a statically bounded number of auxiliary
rows. Its coverage statement also certifies use at any earlier level. -/
structure NodePlan (firstCount : ℕ → ℕ) (m n : ℕ) (E : Envelope Q L) (C : Set G) where
  envOut : Envelope Q L
  k : ℕ
  k_pos : 0 < k
  run :
    ∀ (s : StageRows X (counts firstCount)) (M S : X → X → Prop),
      s.Invariant (levelRel Q L) →
      s.Annotated L (Q.height L (m + 1)) E.label →
      HasBoundedLabels L (Q.height L (m + 1)) C M →
      IsTest (G := G) S →
      HasBoundedLabels L (Q.height L (m + 1)) (Q.ambient (m + 1) : Set G) S →
      ∃ (s' : StageRows X (counts firstCount)) (F : Fin k → CellFamily G X),
        s'.Invariant (levelRel Q L) ∧
        s'.Annotated L (Q.height L (m + 1)) envOut.label ∧ StageRows.Progress n s s' ∧
        AuxiliaryLabels Q L m S F ∧
        ∀ a ≤ n, ∀ x, (∃ o, M o x ∧ goodOrigin Q L a m o) →
          (∀ i, (s'.out a i).assigned x) ∨ Covered F x

/-- The result of a prefix of children of level `n`. The recorded sites
are accurate even after more children, since their assigned carrier classes
are frozen through every lower-level call. -/
structure ScanResult {firstCount : ℕ → ℕ} (m n j k : ℕ)
    (E : Envelope Q L) (D : Set G) (s : StageRows X (counts firstCount))
    (M S : X → X → Prop) where
  state : StageRows X (counts firstCount)
  path : X → X → Prop
  passed : Set X
  aux : Fin k → CellFamily G X
  invariant : state.Invariant (levelRel Q L)
  annotated : state.Annotated L (Q.height L (m + 1)) E.label
  progress : StageRows.Progress n s state
  path_borel : BorelRel path
  path_labels : HasBoundedLabels L (Q.height L (m + 1)) D path
  passed_borel : MeasurableSet passed
  init_path : j = 0 → path = Eq
  path_correct :
    ∀ {t}, StageRows.Progress n state t → ∀ x ∈ passed, ∀ y,
      path x y ↔ RelPow (hop (levelRel Q L (n + 1)) (t.car (n + 1))) j x y
  eligible :
    0 < j → ∀ x ∈ passed, ∀ y,
      RelPow (hop (levelRel Q L (n + 1)) (state.car (n + 1))) (j - 1) x y →
        state.fullyAssigned (n + 1) y
  aux_labels : AuxiliaryLabels Q L m S aux
  failed_covered :
    ∀ x ∉ passed, (∃ o, M o x ∧ goodOrigin Q L (n + 1) m o) → Covered aux x
  lower_covered :
    0 < j → ∀ a ≤ n, ∀ x, (∃ o, M o x ∧ goodOrigin Q L a m o) →
      (∀ i, (state.out a i).assigned x) ∨ Covered aux x

structure ScanPlan (firstCount : ℕ → ℕ) (m n j : ℕ)
    (E : Envelope Q L) (C : Set G) where
  envOut : Envelope Q L
  pathLabel : Set G
  pathControlled : Controlled A (Q.ambient (m + 1)) pathLabel
  k : ℕ
  run :
    ∀ (s : StageRows X (counts firstCount)) (M S : X → X → Prop),
      s.Invariant (levelRel Q L) →
      s.Annotated L (Q.height L (m + 1)) E.label →
      HasBoundedLabels L (Q.height L (m + 1)) C M →
      IsTest (G := G) S →
      HasBoundedLabels L (Q.height L (m + 1)) (Q.ambient (m + 1) : Set G) S →
      Nonempty (ScanResult Q L m n j k envOut pathLabel s M S)

theorem scanPlan_zero (firstCount : ℕ → ℕ) (m n : ℕ) (E : Envelope Q L) (C : Set G) :
    Nonempty (ScanPlan (X := X) Q L firstCount m n 0 E C) := by
  refine ⟨⟨E, {1}, Controlled.of_finite (finite_singleton _)
    (singleton_subset_iff.mpr ((Q.ambient (m + 1)).one_mem)), 0, ?_⟩⟩
  intro s M S hI hA _ _ _
  exact ⟨{
    state := s
    path := Eq
    passed := univ
    aux := Fin.elim0
    invariant := hI
    annotated := hA
    progress := StageRows.Progress.refl n s
    path_borel := measurableSet_eq_fun measurable_fst measurable_snd
    path_labels := boundedLabels_eq L _ {1} (mem_singleton _)
    passed_borel := MeasurableSet.univ
    init_path := fun _ => rfl
    path_correct := fun _ _ _ _ => Iff.rfl
    eligible := fun hj => (Nat.lt_irrefl _ hj).elim
    aux_labels := fun i => i.elim0
    failed_covered := fun x hx => (hx (mem_univ x)).elim
    lower_covered := fun hj => (Nat.lt_irrefl _ hj).elim }⟩

theorem scanPlan_succ {firstCount : ℕ → ℕ} {m n j : ℕ} (hnm : n + 1 ≤ m)
    {E : Envelope Q L} {C : Set G} (hC : Controlled A (Q.ambient (m + 1)) C)
    (old : ScanPlan (X := X) Q L firstCount m n j E C)
    (child : NodePlan (X := X) Q L firstCount m n old.envOut
      (extendPathLabels C old.pathLabel)) :
    Nonempty (ScanPlan (X := X) Q L firstCount m n (j + 1) E C) := by
  classical
  let H := Q.ambient (m + 1)
  let h := Q.height L (m + 1) (X := X)
  let D := old.pathLabel
  let B := levelRel (X := X) Q L (n + 1)
  have hReg := Q.height_regular (X := X) L (m + 1)
  have hDE : D ⊆ H := old.pathControlled.subset_ambient (Q.kernel_le_ambient (m + 1))
  let E' := child.envOut
  let D' := labelComp D (E'.label (n + 1))
  have hD' : Controlled A H D' :=
    controlled_comp old.pathControlled
      ((E'.controlled (n + 1)).mono_ambient (Q.ambient_mono (Nat.succ_le_succ hnm)))
  refine ⟨⟨E', D', hD', old.k + child.k, ?_⟩⟩
  intro s M S hI hA hM hS hSL
  obtain ⟨prev⟩ := old.run s M S hI hA hM hS hSL
  let T := prev.path
  have hTL : HasBoundedLabels L h (H : Set G) T := prev.path_labels.mono_labels hDE
  have hTS := childTest_isTest prev.path_borel hTL.withinOrbit hS
  have hTSL := childTest_labels L h hReg hTL hSL
  have hM' := extendPath_bounded L h hReg hM prev.path_labels
  obtain ⟨t, F, hIts, hAts, hStep, hF, hChild⟩ :=
    child.run prev.state (extendPath M T) (childTest T S) prev.invariant prev.annotated
      hM' hTS hTSL
  let P (i : Fin child.k) :=
    pullCell L h hReg (F i) hS.1 (hF i).1 (hF i).2 hTL prev.path_borel
  have hP (i : Fin child.k) :=
    pullCell_spec L h hReg (F i) hS.1 (hF i).1 (hF i).2 hTL prev.path_borel
  let all : Fin (old.k + child.k) → CellFamily G X := Fin.addCases prev.aux P
  let Z := prev.passed ∩ t.passing (n + 1) T
  let hopAt (u : StageRows X (counts firstCount)) := hop B (u.car (n + 1))
  let T' := RelComp T (hopAt t)
  have hHB : BorelRel (hopAt t) :=
    hop_borel (levelRel_borel Q L (n + 1)) (hAts.car_borel (n + 1))
  have hHL : HasBoundedLabels L h (E'.label (n + 1)) (hopAt t) :=
    hop_labels L h (levelRel_bounded Q L E' h (n + 1)) (hAts.car_labels (n + 1))
  refine ⟨{
    state := t
    path := T'
    passed := Z
    aux := all
    invariant := hIts
    annotated := hAts
    progress := prev.progress.trans hStep
    path_borel := prev.path_borel.comp hHB hTL.withinOrbit
    path_labels := prev.path_labels.comp hHL hReg
    passed_borel := prev.passed_borel.inter
      (hAts.passing_borel (n + 1) prev.path_borel hTL.withinOrbit)
    init_path := fun he => (Nat.succ_ne_zero _ he).elim
    path_correct := ?_
    eligible := ?_
    aux_labels := (AuxiliaryLabels.append Q L (F := prev.aux) (F' := P)
      prev.aux_labels (fun i => (hP i).2))
    failed_covered := ?_
    lower_covered := ?_ }⟩
  · intro u hu x hx y
    have hPaths := prev.path_correct (hStep.trans hu) x hx.1
    constructor
    · rintro ⟨z, htz, hzy⟩
      have hz := hx.2 htz
      exact ⟨z, (hPaths z).mp htz,
        (hu.hop_agrees_at (Nat.lt_succ_self _) hIts hz y).mp hzy⟩
    · rintro ⟨z, hz, hzy⟩
      have htz := (hPaths z).mpr hz
      have hza := hx.2 htz
      exact ⟨z, htz, (hu.hop_agrees_at (Nat.lt_succ_self _) hIts hza y).mpr hzy⟩
  · intro _ x hx y hy
    exact hx.2 ((prev.path_correct hStep x hx.1 y).mpr (by simpa using hy))
  · intro x hx hxOrigin
    apply covered_append.mpr
    by_cases hpx : x ∈ prev.passed
    · right
      have hFail : x ∉ t.passing (n + 1) T := fun ha => hx ⟨hpx, ha⟩
      change ¬ ∀ y, T x y → t.fullyAssigned (n + 1) y at hFail
      push Not at hFail
      obtain ⟨y, hxy, hy⟩ := hFail
      obtain ⟨o, hox, hOrig⟩ := hxOrigin
      have hY : ∃ o, extendPath M T o y ∧ goodOrigin Q L n m o :=
        ⟨o, Or.inr ⟨x, hox, hxy⟩, goodOrigin_mono Q L (Nat.le_succ n) hOrig⟩
      rcases hChild n le_rfl y hY with ha | ⟨i, hi⟩
      · exact (hy ha).elim
      · exact ⟨i, (hP i).1 x |>.mpr ⟨y, hxy, hi⟩⟩
    · exact Or.inl (prev.failed_covered x hpx hxOrigin)
  · intro _ a ha x hx
    by_cases hj : j = 0
    · have hTX : T x x := by change prev.path x x; rw [prev.init_path hj]
      obtain ⟨o, hox, hOrig⟩ := hx
      obtain hDone | ⟨i, hi⟩ := hChild a ha x ⟨o, Or.inr ⟨x, hox, hTX⟩, hOrig⟩
      · exact Or.inl hDone
      · exact Or.inr (covered_append.mpr (Or.inr ⟨i, ((hP i).1 x).mpr ⟨x, hTX, hi⟩⟩))
    · obtain hDone | hCovered := prev.lower_covered (Nat.pos_of_ne_zero hj) a ha x hx
      · exact Or.inl (fun i => (hStep.out_frozen a i).assigned_mono (hDone i))
      · exact Or.inr (covered_append.mpr (Or.inl hCovered))

theorem scanPlan_exists {firstCount : ℕ → ℕ} {m n : ℕ} (hnm : n + 1 ≤ m)
    (childPlan : ∀ E C, Controlled A (Q.ambient (m + 1)) C →
      Nonempty (NodePlan (X := X) Q L firstCount m n E C))
    (E : Envelope Q L) (C : Set G) (hC : Controlled A (Q.ambient (m + 1)) C) (j : ℕ) :
    Nonempty (ScanPlan (X := X) Q L firstCount m n j E C) := by
  induction j with
  | zero => exact scanPlan_zero Q L firstCount m n E C
  | succ j ih =>
    obtain ⟨old⟩ := ih
    obtain ⟨child⟩ := childPlan old.envOut (extendPathLabels C old.pathLabel)
      (extendPath_controlled hC old.pathControlled)
    exact scanPlan_succ Q L hnm hC old child

theorem nodePlan_exists {firstCount : ℕ → ℕ} (cover : StageCoverBound G X A Q L firstCount)
    (m n : ℕ) (hnm : n ≤ m) (E : Envelope Q L) (C : Set G)
    (hC : Controlled A (Q.ambient (m + 1)) C) :
    Nonempty (NodePlan (X := X) Q L firstCount m n E C) := by
  induction n generalizing E C with
  | zero =>
    obtain ⟨localPlan⟩ := localPlan_exists Q L cover m 0 hnm E C hC
    refine ⟨⟨localPlan.envOut, localPlan.k, localPlan.k_pos, ?_⟩⟩
    intro s M S hI hA hM hS hSL
    obtain ⟨t, F, hIt, hAt, hProg, hLabels, hCoverage⟩ :=
      localPlan.run s M S univ hI hA hM hS hSL MeasurableSet.univ
        (fun _ _ y _ _ => Row.diagonal_assigned y)
    refine ⟨t, F, hIt, hAt, hProg, hLabels, ?_⟩
    intro a ha x hx
    have he : a = 0 := Nat.eq_zero_of_le_zero ha
    subst a
    exact hCoverage x (mem_univ x) hx
  | succ n ih =>
    let r := radius firstCount (n + 1)
    obtain ⟨scan⟩ := scanPlan_exists Q L hnm
      (ih ((Nat.le_succ _).trans hnm)) E C hC (r + 1)
    obtain ⟨localPlan⟩ := localPlan_exists Q L cover m (n + 1) hnm scan.envOut C hC
    refine ⟨⟨localPlan.envOut, scan.k + localPlan.k, by have := localPlan.k_pos; omega, ?_⟩⟩
    intro s M S hI hA hM hS hSL
    obtain ⟨pass⟩ := scan.run s M S hI hA hM hS hSL
    have hEligible : ∀ x ∈ pass.passed, ∀ y,
        RelPow (hop (levelRel Q L (n + 1)) (pass.state.car (n + 1))) r x y →
          pass.state.fullyAssigned (n + 1) y := by
      intro x hx y hy
      exact pass.eligible (Nat.succ_pos _) x hx y (by simpa using hy)
    obtain ⟨t, F, hIt, hAt, hProg, hLabels, hCoverage⟩ :=
      localPlan.run pass.state M S pass.passed pass.invariant pass.annotated hM hS hSL
        pass.passed_borel hEligible
    refine ⟨t, Fin.addCases pass.aux F, hIt, hAt,
      (pass.progress.mono (Nat.le_succ n)).trans hProg,
      AuxiliaryLabels.append Q L (F := pass.aux) (F' := F) pass.aux_labels hLabels, ?_⟩
    intro a ha x hx
    by_cases he : a = n + 1
    · subst a
      by_cases hp : x ∈ pass.passed
      · rcases hCoverage x hp hx with hDone | hCovered
        · exact Or.inl hDone
        · exact Or.inr (covered_append.mpr (Or.inr hCovered))
      · exact Or.inr (covered_append.mpr (Or.inl (pass.failed_covered x hp hx)))
    · rcases pass.lower_covered (Nat.succ_pos _) a (by omega) x hx with hDone | hCovered
      · exact Or.inl (fun i => (hProg.out_frozen a i).assigned_mono (hDone i))
      · exact Or.inr (covered_append.mpr (Or.inl hCovered))

end MetabelianHyperfinite.Recursive
