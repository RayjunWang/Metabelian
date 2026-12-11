import MetabelianProof.CoreControl
import MetabelianProof.CoreStageBorel
import MetabelianProof.CoverBands
import MetabelianProof.CoverStatement

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace MetabelianHyperfinite

open Set
open scoped Pointwise

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)] [MulAction G X]
  [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

/-- The fixed-data part of the cover construction, restricted to a single
bounded-height piece with specified stabilizers. -/
def StagePieceCover (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n m : ℕ) (P : {H : Subgroup (G ⧸ A) // H ≤ Q.stage n})
    (C W C' : Set G) (d k : ℕ) : Prop :=
  ∀ (a₀ : ℕ) (F S₀ : Finset G) (U : Set X) (Pm : {H : Subgroup (G ⧸ A) // H ≤ Q.stage m}),
    (∀ g ∈ F, g⁻¹ ∈ F) → (∀ g ∈ S₀, g⁻¹ ∈ S₀) → 1 ∈ F → 1 ∈ S₀ →
    (∀ g ∈ F, g ∈ C ∧ L.len g ≤ a₀) → (S₀ : Set G) ⊆ Q.ambient m →
    MeasurableSet U →
    (∀ x ∈ U, Q.projectedStabilizer n x = P ∧ Q.projectedStabilizer m x = Pm ∧
      Q.height L m x ≤ a₀ ∧ Q.HasWitness L n W x a₀) →
    ∃ (first : Fin (d + 1) → CellFamily G X) (auxiliary : Fin k → CellFamily G X),
      (∀ i, (first i).support ⊆ U ∧ (first i).Separated (moveRel (F : Set G)) ∧
        HasBoundedLabels L (Q.height L m) C' (first i).rel) ∧
      (∀ j, (auxiliary j).support ⊆ U ∧ (auxiliary j).Separated (moveRel (S₀ : Set G)) ∧
        HasBoundedLabels L (Q.height L m) (Q.ambient m : Set G) (auxiliary j).rel) ∧
      ∀ x ∈ U, (∃ i, x ∈ (first i).support) ∨ ∃ j, x ∈ (auxiliary j).support

/-- A bounded-height piece, with a uniform number of auxiliary rows after padding. -/
structure PieceResult (L : ProperIntegerLength G) (h : X → ℕ) (C D : Set G)
    (P S : X → X → Prop) (U : Set X) (d k : ℕ) where
  first : Fin d → CellFamily G X
  auxiliary : Fin k → CellFamily G X
  first_spec : ∀ i, (first i).support ⊆ U ∧ (first i).Separated P ∧
    HasBoundedLabels L h C (first i).rel
  auxiliary_spec : ∀ i, (auxiliary i).support ⊆ U ∧ (auxiliary i).Separated S ∧
    HasBoundedLabels L h D (auxiliary i).rel
  coverage : ∀ x ∈ U, (∃ i, x ∈ (first i).support) ∨ ∃ j, x ∈ (auxiliary j).support

private theorem empty_spec (L : ProperIntegerLength G) (h : X → ℕ)
    (C : Set G) (P : X → X → Prop) (U : Set X) :
    (CellFamily.empty (G := G) (X := X)).support ⊆ U ∧
      (CellFamily.empty (G := G) (X := X)).Separated P ∧
      HasBoundedLabels L h C (CellFamily.empty (G := G) (X := X)).rel :=
  ⟨empty_subset _, fun _ _ hx => hx.elim, id, monotone_id, fun _ _ hf => hf.elim⟩

private theorem controlled_iUnion_finite {I : Type*} [Fintype I] {H : Subgroup G}
    (F : I → Set G) (hF : ∀ i, Controlled A H (F i)) : Controlled A H (⋃ i, F i) := by
  classical
  have hU (J : Finset I) : Controlled A H (⋃ i ∈ J, F i) := by
    induction J using Finset.induction_on with
    | empty => simpa using (Controlled.of_finite (A := A) (H := H)
        (Set.finite_empty : (∅ : Set G).Finite) (empty_subset (H : Set G)))
    | insert i J hJ ih =>
      rw [Finset.set_biUnion_insert]
      exact (hF i).union ih
  simpa using hU Finset.univ

private theorem projectedStabilizer_eq_of_stage {Q : QuotientStages G A} {n m : ℕ}
    (hnm : n ≤ m) {x y : X}
    (h : Q.projectedStabilizer m x = Q.projectedStabilizer m y) :
    Q.projectedStabilizer n x = Q.projectedStabilizer n y := by
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  change Q.stage m ⊓ (MulAction.stabilizer G x).map (QuotientGroup.mk' A) =
    Q.stage m ⊓ (MulAction.stabilizer G y).map (QuotientGroup.mk' A) at h'
  change Q.stage n ⊓ (MulAction.stabilizer G x).map (QuotientGroup.mk' A) =
    Q.stage n ⊓ (MulAction.stabilizer G y).map (QuotientGroup.mk' A)
  rw [← inf_eq_left.mpr (Q.increasing hnm), inf_assoc, h', ← inf_assoc,
    inf_eq_left.mpr (Q.increasing hnm)]

private theorem projectedStabilizer_eq_of_orbit (Q : QuotientStages G A) (m : ℕ)
    {x y : X} (h : (MulAction.orbitRel G X).r x y) :
    Q.projectedStabilizer m x = Q.projectedStabilizer m y := by
  obtain ⟨g, _, rfl⟩ := (orbitRel_iff_move x y).mp h
  exact (Q.projectedStabilizer_smul' m x g).symm

private theorem mergeByParity (L : ProperIntegerLength G) (h : X → ℕ) (C : Set G)
    (T : X → X → Prop) (U : Set X) (band code : X → ℕ) (q : ℕ)
    (F : ℕ × ℕ → Fin q → CellFamily G X)
    (hF : ∀ ij a, (F ij a).support ⊆ {x | x ∈ U ∧ band x = ij.1 ∧ code x = ij.2} ∧
      (F ij a).Separated T ∧ HasBoundedLabels L h C (F ij a).rel)
    (hIndex : ∀ x ∈ U, max (band x) (code x) ≤ h x)
    (hGap : ∀ ⦃x y⦄, T x y → band x % 2 = band y % 2 → band x = band y ∧ code x = code y) :
    ∃ FF : Fin (q + q) → CellFamily G X,
      (∀ i, (FF i).support ⊆ U ∧ (FF i).Separated T ∧ HasBoundedLabels L h C (FF i).rel) ∧
      ∀ x, (∃ ij a, x ∈ (F ij a).support) → ∃ a, x ∈ (FF a).support := by
  classical
  let layer (p : ℕ) (a : Fin q) (ij : ℕ × ℕ) : CellFamily G X :=
    if ij.1 % 2 = p then F ij a else CellFamily.empty
  have hLayer (p : ℕ) (a : Fin q) (ij : ℕ × ℕ) :
      (layer p a ij).support ⊆ {x | x ∈ U ∧ band x = ij.1 ∧ code x = ij.2} ∧
      (layer p a ij).Separated T ∧ HasBoundedLabels L h C (layer p a ij).rel := by
    by_cases he : ij.1 % 2 = p
    · simpa only [layer, if_pos he] using hF ij a
    · simpa only [layer, if_neg he] using empty_spec L h C T
        {x | x ∈ U ∧ band x = ij.1 ∧ code x = ij.2}
  have hDis (p : ℕ) (a : Fin q) : ∀ ⦃i j⦄,
      ((layer p a i).support ∩ (layer p a j).support).Nonempty → i = j := by
    rintro i j ⟨x, hx, hy⟩
    exact Prod.ext (((hLayer p a i).1 hx).2.1.symm.trans ((hLayer p a j).1 hy).2.1)
      (((hLayer p a i).1 hx).2.2.symm.trans ((hLayer p a j).1 hy).2.2)
  have hPar (p : ℕ) (a : Fin q) (ij : ℕ × ℕ) {x : X} (hx : x ∈ (layer p a ij).support) :
      band x % 2 = p := by
    by_cases he : ij.1 % 2 = p
    · rw [((hLayer p a ij).1 hx).2.1, he]
    · simp [layer, he, CellFamily.empty] at hx
  let stack (p : ℕ) (a : Fin q) := CellFamily.stack (layer p a) (hDis p a)
  have hSpec (p : ℕ) (a : Fin q) :
      (stack p a).support ⊆ U ∧ (stack p a).Separated T ∧ HasBoundedLabels L h C (stack p a).rel := by
    refine ⟨?_, CellFamily.separated_stack (layer p a) (hDis p a) ?_
      (fun ij => (hLayer p a ij).2.1), ?_⟩
    · intro x hx
      obtain ⟨ij, hxi⟩ := mem_iUnion.mp hx
      exact ((hLayer p a ij).1 hxi).1
    · intro i j x y hx hy hxy
      obtain ⟨hb, hc⟩ := hGap hxy ((hPar p a i hx).trans (hPar p a j hy).symm)
      obtain ⟨_, hbx, hcx⟩ := (hLayer p a i).1 hx
      obtain ⟨_, hby, hcy⟩ := (hLayer p a j).1 hy
      exact Prod.ext (hbx.symm.trans (hb.trans hby)) (hcx.symm.trans (hc.trans hcy))
    · refine CellFamily.boundedLabels_stack L h C (layer p a) (hDis p a)
        (fun ij x hx => ?_) (fun ij => (hLayer p a ij).2.2)
      obtain ⟨hxu, hb, hc⟩ := (hLayer p a ij).1 hx
      simpa only [hb, hc] using hIndex x hxu
  refine ⟨Fin.addCases (stack 0) (stack 1), ?_, ?_⟩
  · intro a
    cases a using Fin.addCases with
    | left a => simpa only [Fin.addCases_left] using hSpec 0 a
    | right a => simpa only [Fin.addCases_right] using hSpec 1 a
  · rintro x ⟨ij, a, ha⟩
    have hCases : ij.1 % 2 = 0 ∨ ij.1 % 2 = 1 := by omega
    rcases hCases with he | he
    · refine ⟨a.castAdd q, ?_⟩
      have hc : x ∈ (stack 0 a).support := mem_iUnion.mpr ⟨ij, by simpa only [layer, if_pos he] using ha⟩
      simpa only [Fin.addCases_left] using hc
    · refine ⟨a.natAdd q, ?_⟩
      have hc : x ∈ (stack 1 a).support := mem_iUnion.mpr ⟨ij, by simpa only [layer, if_pos he] using ha⟩
      simpa only [Fin.addCases_right] using hc

private noncomputable def finiteLabels (L : ProperIntegerLength G) (C : Set G) (a : ℕ) : Finset G :=
  ((L.finite_ball a).inter_of_right C).toFinset

private theorem mem_finiteLabels (L : ProperIntegerLength G) (C : Set G) (a : ℕ) (g : G) :
    g ∈ finiteLabels L C a ↔ g ∈ C ∧ L.len g ≤ a := by
  classical
  exact Set.Finite.mem_toFinset _

private theorem finiteLabels_inv (L : ProperIntegerLength G) (C : Set G) (a : ℕ)
    (hC : ∀ ⦃g⦄, g ∈ C → g⁻¹ ∈ C) :
    ∀ g ∈ finiteLabels L C a, g⁻¹ ∈ finiteLabels L C a := by
  intro g hg
  obtain ⟨hgC, hgL⟩ := (mem_finiteLabels L C a g).mp hg
  exact (mem_finiteLabels L C a g⁻¹).mpr ⟨hC hgC, by rwa [L.len_inv]⟩

/-- Uniform fixed-piece bounds imply the full two-scale cover, by alternating
height bands and splitting each band by its projected stabilizer. -/
theorem stageCoverBound_of_pieces (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (d : ℕ → ℕ)
    (piece : ∀ n m, 1 ≤ n → n ≤ m → ∀ C W : Set G,
      Controlled A (Q.ambient n) C → Controlled A (Q.ambient n) W →
      1 ∈ C → (∀ ⦃g⦄, g ∈ C → g⁻¹ ∈ C) →
      ∀ P : {H : Subgroup (G ⧸ A) // H ≤ Q.stage n}, Q.code n P ≤ m →
      ∃ (C' : Set G) (k : ℕ), Controlled A (Q.ambient n) C' ∧ 0 < k ∧
        StagePieceCover (X := X) Q L n m P C W C' (d n) k) :
    StageCoverBound G X A Q L (fun n => 2 * (d n + 1)) := by
  classical
  intro n m hn hnm C W hC hW
  let D : Set G := {1} ∪ (C ∪ C⁻¹)
  have hD : Controlled A (Q.ambient n) D :=
    (Controlled.of_finite (finite_singleton _) (singleton_subset_iff.mpr (Q.ambient n).one_mem)).union
      (hC.union hC.inv)
  have hDC : C ⊆ D := fun g hg => Or.inr (Or.inl hg)
  have hD₁ : 1 ∈ D := Or.inl (mem_singleton _)
  have hDinv : ∀ ⦃g⦄, g ∈ D → g⁻¹ ∈ D := by
    intro g hg
    rcases hg with hg | hg | hg
    · left
      simpa only [mem_singleton_iff, inv_eq_one] using hg
    · exact Or.inr (Or.inr (by simpa only [Set.mem_inv, inv_inv] using hg))
    · exact Or.inr (Or.inl hg)
  let I := {P : {H : Subgroup (G ⧸ A) // H ≤ Q.stage n} // Q.code n P ≤ m}
  let codeI (P : I) : Fin (m + 1) := ⟨Q.code n P.val, Nat.lt_succ_of_le P.property⟩
  have hCodeI : Function.Injective codeI := fun a b eq =>
    Subtype.ext ((Q.injectiveCode n) (congrArg Fin.val eq))
  letI : Fintype I := Fintype.ofInjective codeI hCodeI
  have hPiece (P : I) : ∃ (C' : Set G) (k : ℕ), Controlled A (Q.ambient n) C' ∧ 0 < k ∧
      StagePieceCover (X := X) Q L n m P.val D W C' (d n) k :=
    piece n m hn hnm D W hD hW hD₁ hDinv P.val P.property
  choose C' k hC' hk hPlan using hPiece
  let C₁ := ⋃ P, C' P
  let K := max 1 (Finset.univ.sup k)
  have hK (P : I) : k P ≤ K := (Finset.le_sup (f := k) (Finset.mem_univ P)).trans (le_max_right _ _)
  refine ⟨C₁, controlled_iUnion_finite C' hC', K + K, by
    have : 1 ≤ K := le_max_left _ _
    omega, ?_⟩
  intro P S U hP hS hU hPL hSL hUL
  obtain ⟨p, hp, hPLabel⟩ := hPL
  obtain ⟨s, hs, hSLabel⟩ := hSL
  obtain ⟨w, hw, hWLabel⟩ := hUL
  let h := Q.height L m (X := X)
  let band (x : X) := HeightBands.index p s (h x)
  let code (x : X) := Q.code m (Q.projectedStabilizer m x)
  let U₀ (ij : ℕ × ℕ) := {x | x ∈ U ∧ band x = ij.1 ∧ code x = ij.2}
  have hHeight : Measurable h := Q.measurable_height L m
  have hBand : Measurable band := HeightBands.measurable_index p s hHeight
  have hCode : Measurable code := Q.measurable_code m
  have hU₀ (ij : ℕ × ℕ) : MeasurableSet (U₀ ij) :=
    hU.inter (((measurableSet_singleton ij.1).preimage hBand).inter
      ((measurableSet_singleton ij.2).preimage hCode))
  have hIndex (x : X) (_ : x ∈ U) : max (band x) (code x) ≤ h x :=
    max_le (HeightBands.index_le p s (h x))
      ((Q.stabilizerHeight_code_le L m x).trans (Q.stabilizerHeight_le_height L
        (hn.trans hnm) le_rfl x))
  let T (u v : ℕ) := ∃ x y, h x = u ∧ h y = v ∧ (P x y ∨ S x y)
  have hTs : ∀ ⦃u v⦄, T u v → T v u := by
    rintro u v ⟨x, y, hx, hy, hxy | hxy⟩
    · exact ⟨y, x, hy, hx, Or.inl (hP.2.1 hxy)⟩
    · exact ⟨y, x, hy, hx, Or.inr (hS.2.1 hxy)⟩
  have hTm : ∀ ⦃u v⦄, T u v → v ≤ u + 2 * max (p u) (s u) := by
    rintro u v ⟨x, y, rfl, rfl, hxy | hxy⟩
    · obtain ⟨g, _, rfl, hg⟩ := (hPLabel hxy).1
      exact (Q.height_regular L m g x).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hg.trans (le_max_left _ _))) _)
    · obtain ⟨g, _, rfl, hg⟩ := (hSLabel hxy).1
      exact (Q.height_regular L m g x).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hg.trans (le_max_right _ _))) _)
  have hGap {x y : X} (hxy : P x y ∨ S x y) (he : band x % 2 = band y % 2) :
      band x = band y ∧ code x = code y := by
    refine ⟨HeightBands.gap p s T hTs hTm hp hs ⟨x, y, rfl, rfl, hxy⟩ he, ?_⟩
    have hOrbit : (MulAction.orbitRel G X).r x y :=
      hxy.elim (fun hp => hP.2.2.2 hp) (fun hs => hS.2.2.2 hs)
    exact congrArg (Q.code m) (projectedStabilizer_eq_of_orbit Q m hOrbit)
  have hLocal (ij : ℕ × ℕ) :
      Nonempty (PieceResult L h C₁ (Q.ambient m : Set G) P S (U₀ ij) (d n + 1) K) := by
    by_cases hNon : (U₀ ij).Nonempty
    · obtain ⟨z, hz⟩ := hNon
      let Pn : I := ⟨Q.projectedStabilizer n z, (hWLabel z hz.1).1⟩
      let Pm := Q.projectedStabilizer m z
      let upper := bandCutoff p s (ij.1 + 1)
      let a := max upper (max (p upper) (max (s upper) (w upper)))
      let F := finiteLabels L D a
      let S₀ := finiteLabels L (Q.ambient m : Set G) a
      have hUp {x : X} (hx : x ∈ U₀ ij) : h x ≤ upper :=
        ((HeightBands.index_eq_iff p s (h x) ij.1).mp hx.2.1).2.le
      have hA₁ : upper ≤ a := le_max_left _ _
      have hA₂ : p upper ≤ a := (le_max_left _ _).trans (le_max_right _ _)
      have hA₃ : s upper ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hA₄ : w upper ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hPm {x : X} (hx : x ∈ U₀ ij) : Q.projectedStabilizer m x = Pm :=
        Q.injectiveCode m (hx.2.2.trans hz.2.2.symm)
      have hInputs (x : X) (hx : x ∈ U₀ ij) :
          Q.projectedStabilizer n x = Pn.val ∧ Q.projectedStabilizer m x = Pm ∧
          h x ≤ a ∧ Q.HasWitness L n W x a := by
        obtain ⟨l, hl, hwl⟩ := (hWLabel x hx.1).2
        exact ⟨projectedStabilizer_eq_of_stage hnm (hPm hx), hPm hx, (hUp hx).trans hA₁,
          l, hl, fun g hg => ⟨(hwl g hg).1, (hwl g hg).2.1,
            (hwl g hg).2.2.trans ((hw (hUp hx)).trans hA₄)⟩⟩
      have hFirstMoves {x y : X} (hx : x ∈ U₀ ij) (hxy : P x y) : moveRel (F : Set G) x y := by
        obtain ⟨g, hg, hxy, hgL⟩ := (hPLabel hxy).1
        exact ⟨g, (mem_finiteLabels L D a g).mpr ⟨hDC hg, hgL.trans ((hp (hUp hx)).trans hA₂)⟩, hxy⟩
      have hAuxMoves {x y : X} (hx : x ∈ U₀ ij) (hxy : S x y) : moveRel (S₀ : Set G) x y := by
        obtain ⟨g, hg, hxy, hgL⟩ := (hSLabel hxy).1
        exact ⟨g, (mem_finiteLabels L (Q.ambient m : Set G) a g).mpr
          ⟨hg, hgL.trans ((hs (hUp hx)).trans hA₃)⟩, hxy⟩
      obtain ⟨Fst, Aux, hFst, hAux, hAll⟩ := hPlan Pn a F S₀ (U₀ ij) Pm
        (finiteLabels_inv L D a hDinv)
        (finiteLabels_inv L (Q.ambient m : Set G) a (fun _ hg => (Q.ambient m).inv_mem hg))
        ((mem_finiteLabels L D a 1).mpr ⟨hD₁, by simp [L.len_one]⟩)
        ((mem_finiteLabels L (Q.ambient m : Set G) a 1).mpr ⟨(Q.ambient m).one_mem, by simp [L.len_one]⟩)
        (fun g hg => (mem_finiteLabels L D a g).mp hg)
        (fun g hg => ((mem_finiteLabels L (Q.ambient m : Set G) a g).mp hg).1)
        (hU₀ ij) hInputs
      let aux (j : Fin K) : CellFamily G X :=
        if hj : j.val < k Pn then Aux ⟨j.val, hj⟩ else CellFamily.empty
      refine ⟨⟨Fst, aux, ?_, ?_, ?_⟩⟩
      · intro i
        obtain ⟨hi, hiS, hiL⟩ := hFst i
        exact ⟨hi, fun _ _ hx hy hxy => hiS hx hy (hFirstMoves (hi hx) hxy),
          hiL.mono_labels (subset_iUnion C' Pn)⟩
      · intro j
        by_cases hj : j.val < k Pn
        · simp only [aux, dif_pos hj]
          obtain ⟨hjU, hjS, hjL⟩ := hAux ⟨j.val, hj⟩
          exact ⟨hjU, fun _ _ hx hy hxy => hjS hx hy (hAuxMoves (hjU hx) hxy), hjL⟩
        · simpa only [aux, dif_neg hj] using empty_spec L h (Q.ambient m : Set G) S (U₀ ij)
      · intro x hx
        rcases hAll x hx with hAny | ⟨j, hj⟩
        · exact Or.inl hAny
        · exact Or.inr ⟨j.castLE (hK Pn), by simpa only [aux, Fin.val_castLE, dif_pos j.isLt] using hj⟩
    · exact ⟨⟨fun _ => CellFamily.empty, fun _ => CellFamily.empty,
        fun _ => empty_spec L h C₁ P (U₀ ij), fun _ => empty_spec L h (Q.ambient m : Set G) S (U₀ ij),
        fun x hx => (hNon ⟨x, hx⟩).elim⟩⟩
  let localResult (ij : ℕ × ℕ) := Classical.choice (hLocal ij)
  obtain ⟨Fst, hFst, hFstCover⟩ := mergeByParity L h C₁ P U band code (d n + 1)
    (fun ij => (localResult ij).first) (fun ij => (localResult ij).first_spec)
    hIndex (fun _ _ hxy => hGap (Or.inl hxy))
  obtain ⟨Aux, hAux, hAuxCover⟩ := mergeByParity L h (Q.ambient m : Set G) S U band code K
    (fun ij => (localResult ij).auxiliary) (fun ij => (localResult ij).auxiliary_spec)
    hIndex (fun _ _ hxy => hGap (Or.inr hxy))
  let castSize : 2 * (d n + 1) = (d n + 1) + (d n + 1) := Nat.two_mul _
  refine ⟨fun i => Fst (i.cast castSize), Aux, fun i => hFst (i.cast castSize), hAux, ?_⟩
  intro x hx
  let ij := (band x, code x)
  rcases (localResult ij).coverage x ⟨hx, rfl, rfl⟩ with ⟨j, hj⟩ | ⟨j, hj⟩
  · obtain ⟨a, ha⟩ := hFstCover x ⟨ij, j, hj⟩
    exact Or.inl ⟨a.cast castSize.symm, by simpa using ha⟩
  · exact Or.inr (hAuxCover x ⟨ij, j, hj⟩)

end MetabelianHyperfinite
