import MetabelianProof.RecursiveGeometry
import MetabelianProof.CoreLabels

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

open Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

theorem rowAssigned_borel {R : Row X} (hR : BorelRel R.rel) :
    MeasurableSet {x | R.assigned x} :=
  hR.preimage (measurable_id.prodMk measurable_id)

theorem append_borel {R S : Row X} (hR : BorelRel R.rel) (hS : BorelRel S.rel) :
    BorelRel (R.append S).rel :=
  hR.or (hS.restrict (rowAssigned_borel hR).compl)

theorem boundedLabels_append (L : ProperIntegerLength G) (h : X → ℕ)
    {C D : Set G} {R S : Row X}
    (hR : HasBoundedLabels L h C R.rel) (hS : HasBoundedLabels L h D S.rel) :
    HasBoundedLabels L h (C ∪ D) (R.append S).rel :=
  (hR.union hS).mono_rel (by
    rintro x y (h | ⟨_, _, h⟩)
    · exact Or.inl h
    · exact Or.inr h)

/-- Package a row whose possible displacements are bounded at each point. -/
def cellOfRow (L : ProperIntegerLength G) (h : X → ℕ) (C : Set G)
    (R : Row X) (hR : BorelRel R.rel) (hC : HasBoundedLabels L h C R.rel) : CellFamily G X where
  support := {x | R.assigned x}
  rel := R.rel
  measurable_support := rowAssigned_borel hR
  measurable_rel := hR
  endpoints_mem := by intro x y hxy; exact ⟨R.left_assigned hxy, R.right_assigned hxy⟩
  refl := by intro x h; exact h
  symm := R.symm
  trans := R.trans
  finite_class := hC.finite_class
  within_orbit := by
    intro x y hxy
    exact (orbitRel_iff_move x y).mp (hC.withinOrbit x y hxy)

theorem rowOfCell_cellOfRow (L : ProperIntegerLength G) (h : X → ℕ) (C : Set G)
    (R : Row X) (hR : BorelRel R.rel) (hC : HasBoundedLabels L h C R.rel) :
    rowOfCell (cellOfRow L h C R hR hC) = R := by cases R; rfl

theorem hop_borel {c : ℕ} {R : Fin c → Row X} {B : X → X → Prop}
    (hB : BorelRel B) (hR : ∀ j, BorelRel (R j).rel) : BorelRel (hop B R) :=
  hB.or (BorelRel.iUnion hR)

omit [MeasurableSpace X] in
theorem hop_orbit {c : ℕ} {R : Fin c → Row X} {B : X → X → Prop}
    (hB : B ≤ (MulAction.orbitRel G X).r)
    (hR : ∀ j, (R j).rel ≤ (MulAction.orbitRel G X).r) :
    hop B R ≤ (MulAction.orbitRel G X).r := by
  rintro x y (h | ⟨i, h⟩)
  · exact hB x y h
  · exact hR i x y h

omit [MeasurableSpace X] in
theorem hop_labels (L : ProperIntegerLength G) (h : X → ℕ)
    {C : Set G} {B : X → X → Prop} {c : ℕ} {R : Fin c → Row X}
    (hB : HasBoundedLabels L h C B) (hR : ∀ i, HasBoundedLabels L h C (R i).rel) :
    HasBoundedLabels L h C (hop B R) := by
  classical
  have hh := HasBoundedLabels.iUnion_finset (L := L) (h := h)
    (Finset.univ : Finset (Fin c)) (fun _ => C) (fun i => (R i).rel) (fun i _ => hR i)
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin c)), (fun _ : Fin c => C) i) ⊆ C := by
    simp only [Finset.mem_univ, iUnion_true]
    exact iUnion_subset fun _ => Subset.rfl
  have h' : HasBoundedLabels L h C (fun x y => ∃ i, (R i).rel x y) :=
    (hh.mono_labels hsub).mono_rel fun x y ⟨i, hi⟩ => ⟨i, Finset.mem_univ _, hi⟩
  exact (hB.union h').mono_labels (union_subset Subset.rfl Subset.rfl)

section Borel

variable [Countable G] [MeasurableConstSMul G X]

theorem wave_borel {B : X → X → Prop} (R : Row X) (S : X → X → Prop)
    (hB : BorelRel B) (hR : BorelRel R.rel) (hS : BorelRel S)
    (hBo : B ≤ (MulAction.orbitRel G X).r)
    (hRo : R.rel ≤ (MulAction.orbitRel G X).r)
    (hSo : S ≤ (MulAction.orbitRel G X).r) (i : ℕ) :
    BorelRel (wave B R S i) ∧ wave B R S i ≤ (MulAction.orbitRel G X).r := by
  induction i with
  | zero => exact ⟨hS.comp hR hSo, RelComp.withinOrbit hSo hRo⟩
  | succ i ih =>
    have he : wave B R S (i + 1) = RelComp (RelComp (wave B R S i) B) R.rel := by
      ext p x
      simp only [wave, RelComp]
      constructor
      · rintro ⟨z,y,hz,hy,hx⟩
        exact ⟨y,⟨z,hz,hy⟩,hx⟩
      · rintro ⟨y,⟨z,hz,hy⟩,hx⟩
        exact ⟨z,y,hz,hy,hx⟩
    rw [he]
    exact ⟨(ih.1.comp hB ih.2).comp hR (RelComp.withinOrbit ih.2 hBo),
      RelComp.withinOrbit (RelComp.withinOrbit ih.2 hBo) hRo⟩

omit [Countable G] [MeasurableConstSMul G X] in
theorem finSeed_borel {c : ℕ} (F : Fin c → CellFamily G X) {Z : Set X}
    (hZ : MeasurableSet Z) (j : Fin c) : BorelRel (finSeed F Z j) :=
  (F j).measurable_rel.inter (hZ.preimage measurable_snd)

theorem waveCell_borel {c : ℕ} {B : X → X → Prop} (R : Fin c → Row X)
    (F : Fin c → CellFamily G X) {Z : Set X}
    (hZ : MeasurableSet Z) (hB : BorelRel B)
    (hBo : B ≤ (MulAction.orbitRel G X).r)
    (hR : ∀ j, BorelRel (R j).rel) (hRo : ∀ j, (R j).rel ≤ (MulAction.orbitRel G X).r)
    (j : Fin c) (i : ℕ) :
    BorelRel (wave B (R j) (finSeed F Z j) i) ∧
    wave B (R j) (finSeed F Z j) i ≤ (MulAction.orbitRel G X).r :=
  wave_borel (R j) _ hB (hR j) (finSeed_borel F hZ j) hBo (hRo j)
    (fun p x h => (F j).withinOrbit p x h.1) i

theorem reaches_borel {I : Type*} {W : I → X → X → Prop}
    (hW : ∀ i, BorelRel (W i)) (hO : ∀ i, W i ≤ (MulAction.orbitRel G X).r) (i : I) :
    MeasurableSet {x | reaches W i x} := by
  rw [show {x | reaches W i x} = RelImage (W i) univ by ext x; simp [reaches, RelImage]]
  exact measurableSet_relImage (hW i) (hO i) MeasurableSet.univ

theorem first_borel {I : Type*} [LinearOrder I] [Countable I] {W : I → X → X → Prop}
    (hW : ∀ i, BorelRel (W i)) (hO : ∀ i, W i ≤ (MulAction.orbitRel G X).r) (i : I) :
    MeasurableSet {x | first W i x} := by
  have he : {x | first W i x} =
      {x | reaches W i x} ∩ ⋂ j : {j : I // j < i}, {x | ¬reaches W j x} := by
    ext x
    simp only [first, mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall]
  rw [he]
  exact (reaches_borel hW hO i).inter (MeasurableSet.iInter fun j =>
    (reaches_borel hW hO j.val).compl)

theorem waveRow_borel {W : X → X → Prop} (hW : Coherent W) (hMeas : BorelRel W)
    (hO : W ≤ (MulAction.orbitRel G X).r) : BorelRel (waveRow W hW).rel :=
  hMeas.inv.comp hMeas (fun x y h => (MulAction.orbitRel G X).iseqv.symm (hO y x h))

theorem priorityRow_borel {I : Type*} [LinearOrder I] [Countable I]
    {W : I → X → X → Prop} (hW : ∀ i, Coherent (W i))
    (hMeas : ∀ i, BorelRel (W i)) (hO : ∀ i, W i ≤ (MulAction.orbitRel G X).r) :
    BorelRel (priorityRow W hW).rel :=
  BorelRel.iUnion fun i => (waveRow_borel (hW i) (hMeas i) (hO i)).restrict
    (first_borel hMeas hO i)

theorem merge_borel {R : Row X} {W : X → X → Prop}
    (hW : Coherent W) (hSat : ∀ ⦃p x y⦄, W p x → R.rel x y → W p y)
    (hR : BorelRel R.rel) (hMeas : BorelRel W) (hO : W ≤ (MulAction.orbitRel G X).r) :
    BorelRel (merge R W hW hSat).rel :=
  hR.or (waveRow_borel hW hMeas hO)

end Borel

end MetabelianHyperfinite.Recursive
