import MetabelianProof.CoreStageBorel
import MetabelianProof.RecursiveFrame

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace MetabelianHyperfinite.Recursive

open Set

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)] [MulAction G X]
  [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

variable (Q : QuotientStages G A) (L : ProperIntegerLength G)

/-- First-family counts expressed in the zero-based recursion. -/
def counts (firstCount : ℕ → ℕ) (n : ℕ) : ℕ := firstCount (n + 1)

def radius (firstCount : ℕ → ℕ) (n : ℕ) : ℕ := 2 * (counts firstCount (n + 1) + 1) + 3

def Covered {k : ℕ} (F : Fin k → CellFamily G X) (x : X) : Prop :=
  ∃ i, x ∈ (F i).support

theorem measurableSet_candidate (n m : ℕ) (C : Set G) (b : ℕ → ℕ) :
    MeasurableSet (candidate Q L n m C b : Set X) := by
  have hB : Measurable (fun x : X => m + 1 + 2 * b (Q.height L (m + 1) x)) :=
    (measurable_of_countable (fun t : ℕ => m + 1 + 2 * b t)).comp (Q.measurable_height L (m + 1))
  exact ((Q.measurable_code (n + 1)) (measurableSet_Iic : MeasurableSet (Iic (m + 1)))).inter
    (Q.measurableSet_hasWitness L (n + 1) (candidateLabels Q L n m C) hB)

theorem levelRel_borel (n : ℕ) : BorelRel (levelRel Q L n : X → X → Prop) :=
  moveRel_measurable _

theorem powHop_isTest {c : ℕ} (m n p : ℕ) (E : Envelope Q L)
    {s : StageRows X c} (ha : s.Annotated L (Q.height L (m + 1)) E.label) :
    IsTest (G := G) (RelPow (hop (levelRel Q L n) (s.car n)) p) := by
  let B := levelRel (X := X) Q L n
  have hB := levelRel_bounded (X := X) Q L E (Q.height L (m + 1)) n
  have hHop := hop_labels L _ hB (ha.car_labels n)
  have hGraph := RelPow.borel (hop_borel (levelRel_borel Q L n) (ha.car_borel n))
    hHop.withinOrbit p
  exact ⟨pow_refl (hop_refl (levelRel_refl Q L n) (s.car n)) p,
    fun _ _ => pow_reverse (hop_symm (fun ⦃_ _⦄ => levelRel_symm Q L n) (s.car n)),
    hGraph.1, fun x y hxy => hGraph.2 x y hxy⟩

/-- The bound and returned-family count of a single trial are known before choosing tests. -/
structure LocalPlan (firstCount : ℕ → ℕ) (m n : ℕ) (E : Envelope Q L) (C : Set G) where
  envOut : Envelope Q L
  k : ℕ
  k_pos : 0 < k
  run :
    ∀ (s : StageRows X (counts firstCount)) (M S : X → X → Prop) (Z : Set X),
      s.Invariant (levelRel Q L) →
      s.Annotated L (Q.height L (m + 1)) E.label →
      HasBoundedLabels L (Q.height L (m + 1)) C M →
      IsTest (G := G) S →
      HasBoundedLabels L (Q.height L (m + 1)) (Q.ambient (m + 1) : Set G) S →
      MeasurableSet Z →
      (∀ x ∈ Z, ∀ y, RelPow (hop (levelRel Q L n) (s.car n)) (radius firstCount n) x y →
        s.fullyAssigned n y) →
      ∃ (s' : StageRows X (counts firstCount)) (F : Fin k → CellFamily G X),
        s'.Invariant (levelRel Q L) ∧
        s'.Annotated L (Q.height L (m + 1)) envOut.label ∧ StageRows.Progress n s s' ∧
        (∀ i, (F i).Separated S ∧
          HasBoundedLabels L (Q.height L (m + 1)) (Q.ambient (m + 1) : Set G) (F i).rel) ∧
        ∀ x ∈ Z, (∃ o, M o x ∧ goodOrigin Q L n m o) →
          (∀ i, (s'.out n i).assigned x) ∨ Covered F x

theorem localPlan_exists {firstCount : ℕ → ℕ} (cover : StageCoverBound G X A Q L firstCount)
    (m n : ℕ) (hnm : n ≤ m) (E : Envelope Q L) (C : Set G)
    (hC : Controlled A (Q.ambient (m + 1)) C) :
    Nonempty (LocalPlan (X := X) Q L firstCount m n E C) := by
  classical
  let r := radius firstCount n
  let H := E.label n
  obtain ⟨D, hD, k, hk, hCover⟩ := cover (n + 1) (m + 1) (by omega) (by omega)
    (labelPow H (2 * r + 2)) (candidateLabels Q L n m C)
    (controlled_pow (E.controlled n) _) (candidateLabels_controlled Q L n m hC)
  let W := waveLabels H D r
  have hW : Controlled A (Q.ambient (n + 1)) W := controlled_wave (E.controlled n) hD r
  let E' := E.grow n W hW
  refine ⟨⟨E', k, hk, ?_⟩⟩
  intro s M S Z hInv hAnn hM hS hSL hZ hEligible
  let h := Q.height L (m + 1) (X := X)
  let B := levelRel (X := X) Q L n
  let R := s.car n
  let P := RelPow (hop B R) (2 * r + 2)
  have hReg := Q.height_regular (X := X) L (m + 1)
  have hBL : HasBoundedLabels L h H B := levelRel_bounded Q L E h n
  have hRL : ∀ j, HasBoundedLabels L h H (R j).rel := hAnn.car_labels n
  have hPL := labels_pow L h hReg (hop_labels L h hBL hRL) (2 * r + 2)
  obtain ⟨b, hb, hM⟩ := hM
  let U := candidate Q L n m C b (X := X)
  have hUb : ∃ f : ℕ → ℕ, Monotone f ∧ ∀ x ∈ U,
      Q.code (n + 1) (Q.projectedStabilizer (n + 1) x) ≤ m + 1 ∧
      Q.HasWitness L (n + 1) (candidateLabels Q L n m C) x (f (h x)) :=
    ⟨fun t => m + 1 + 2 * b t,
      fun u v huv => Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hb huv)) _, fun _ hx => hx⟩
  have hRef : ∀ x, B x x := levelRel_refl (X := X) Q L n
  have hSym : ∀ ⦃x y⦄, B x y → B y x := fun ⦃_ _⦄ => levelRel_symm Q L n
  have hHopL : HasBoundedLabels L h H (hop B R) := hop_labels L h hBL hRL
  have hHopB : BorelRel (hop B R) := hop_borel (levelRel_borel Q L n) (hAnn.car_borel n)
  have hPB : BorelRel P := (RelPow.borel hHopB hHopL.withinOrbit (2 * r + 2)).1
  have hP : IsTest (G := G) P := by
    refine ⟨?_, ?_, hPB, fun x y hxy => hPL.withinOrbit x y hxy⟩
    · intro x
      exact pow_refl (hop_refl hRef R) (2 * r + 2) x
    · intro x y hxy
      exact pow_reverse (hop_symm hSym R) hxy
  obtain ⟨F, aux, hF, hAux, hAll⟩ := hCover P S U hP hS
    (measurableSet_candidate (X := X) Q L n m C b) hPL hSL hUb
  have hSep : ∀ j, (F j).Separated P := fun j => (hF j).2.1
  have hFL : ∀ j, HasBoundedLabels L h D (F j).rel := fun j => (hF j).2.2
  have hr : 2 * (counts firstCount (n + 1) + 1) + 1 ≤ r := by unfold r radius; omega
  have hDom : ∀ x ∈ Z, ∀ y, RelPow (hop B R) r x y → ∀ j, (R j).assigned y :=
    fun x hx y hxy j => (hInv.dom n j y).mpr (hEligible x hx y hxy j.succ)
  let T := trialOfCells hRef hSym r hr R F Z hSep hDom
  have hGrow := E.label_le_grow n W hW
  have hWave := E.subset_grow n W hW
  have hAnn' : (s.trialStep n T).Annotated L h E'.label :=
    s.trialStep_annotated T hAnn hGrow E'.monotone
      (trialOfCells_output_borel L h hRef hSym r hr R F hSep hDom hZ
        (levelRel_borel Q L n) (hAnn.car_borel n) hBL hRL)
      (trialOfCells_merged_borel L h hRef hSym r hr R F hSep hDom hZ
        (levelRel_borel Q L n) (hAnn.car_borel n) hBL hRL)
      (fun i => (trialOfCells_output_labels L h hReg hRef hSym r hr R F hSep hDom
        hBL hRL hFL i).mono_labels hWave)
      (fun j => (trialOfCells_merged_labels L h hReg hRef hSym r hr R F hSep hDom
        hBL hRL hFL j).mono_labels (union_subset (hGrow n) hWave))
  refine ⟨s.trialStep n T, aux, s.trialStep_invariant T hInv rfl hRef hSym,
    hAnn', s.trialStep_progress T rfl, fun i => (hAux i).2, ?_⟩
  rintro x hx ⟨o, hox, ho⟩
  obtain ⟨g, hg, hgx, hlen⟩ := (hM hox).2
  have hxU : x ∈ U := mem_candidate_of_origin Q L hnm ho hg hgx hlen
  rcases hAll x hxU with ⟨j, hj⟩ | hAux
  · left
    intro i
    rw [s.trialStep_out_eq T, Row.assigned_append]
    exact Or.inr (T.covered_eventually hRef
      ⟨j, x, seed_covered R F Z hx hj (hDom x hx x (pow_refl (hop_refl hRef R) r x) j)⟩ i)
  · exact Or.inr hAux

end MetabelianHyperfinite.Recursive
