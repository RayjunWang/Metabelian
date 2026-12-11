import MetabelianProof.PaletteGraph
import MetabelianProof.CoreRelations

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set LocalHirschHyperfinite.FiniteNeighborColoring

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- Compress an enumeration of candidates to the actual degree before
coloring, removing repetitions while preserving measurability. -/
theorem exists_color_of_bounded_degree {R : X → X → Prop} (hR : BorelRel R)
    (hs : ∀ ⦃x y⦄, R x y → R y x) {n d : ℕ} (f : Fin n → X → X)
    (hf : ∀ i, Measurable (f i)) (hCover : ∀ x y, R x y → ∃ i, f i x = y)
    (hDegree : ∀ x, ∃ V : Finset X, V.card ≤ d ∧ ∀ y, R x y → y ∈ V) :
    ∃ c : X → Fin (d + 1), Measurable c ∧ ∀ x y, x ≠ y → R x y → c x ≠ c y := by
  classical
  let T (x : X) := Finset.univ.filter (fun i : Fin n =>
    R x (f i x) ∧ ∀ j : Fin n, j < i → f j x ≠ f i x)
  have hT (x : X) (i : Fin n) :
      i ∈ T x ↔ R x (f i x) ∧ ∀ j : Fin n, j < i → f j x ≠ f i x := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have hMeasT (i : Fin n) : MeasurableSet {x | i ∈ T x} := by
    have he : {x | i ∈ T x} = {x | R x (f i x)} ∩
        ⋂ j : Fin n, {x | ¬j < i ∨ f j x ≠ f i x} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, hT]
      exact and_congr_right (fun _ => forall_congr' (fun j => by tauto))
    rw [he]
    exact (hR.preimage (measurable_id.prodMk (hf i))).inter
      (MeasurableSet.iInter (fun j => (MeasurableSet.const _).union
        (measurableSet_eq_fun (hf j) (hf i)).compl))
  have hMeasEq (U : Finset (Fin n)) : MeasurableSet {x | T x = U} := by
    let V (i : Fin n) : Set X := {x | i ∈ T x}
    have he : {x | T x = U} = ⋂ i : Fin n, {x | i ∈ T x ↔ i ∈ U} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact Finset.ext_iff
    rw [he]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ U
    · simpa only [hi, iff_true] using hMeasT i
    · have h := (hMeasT i).compl
      change MeasurableSet {x | i ∉ T x} at h
      simpa only [hi, iff_false] using h
  have hCard (x : X) : (T x).card ≤ d := by
    obtain ⟨V, hV, hCov⟩ := hDegree x
    have hInj : Set.InjOn (fun i => f i x) (T x : Set (Fin n)) := by
      intro i hi j hj he
      rcases lt_trichotomy i j with h | h | h
      · exact False.elim (((hT x j).mp hj).2 i h he)
      · exact h
      · exact False.elim (((hT x i).mp hi).2 j h he.symm)
    rw [← Finset.card_image_of_injOn hInj]
    exact (Finset.card_le_card (by
      rintro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact hCov _ ((hT x i).mp hi).1)).trans hV
  let enum (U : Finset (Fin n)) : Fin U.card ≃ U :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let edgeOn (U : Finset (Fin n)) (i : Fin d) (x : X) :=
    if hi : i.val < U.card then f ((enum U) ⟨i.val, hi⟩).val x else x
  let edge (i : Fin d) (x : X) := edgeOn (T x) i x
  have hEdgeOn (U : Finset (Fin n)) (i : Fin d) : Measurable (edgeOn U i) := by
    by_cases hi : i.val < U.card
    · simpa only [edgeOn, dif_pos hi] using hf ((enum U) ⟨i.val, hi⟩).val
    · unfold edgeOn
      simp only [dif_neg hi]
      exact measurable_id
  have hEdge (i : Fin d) : Measurable (edge i) := by
    intro U hU
    have he : edge i ⁻¹' U = ⋃ T' : Finset (Fin n), {x | T x = T'} ∩ edgeOn T' i ⁻¹' U := by
      ext x
      simp [edge]
    rw [he]
    exact MeasurableSet.iUnion fun T' => (hMeasEq T').inter (hEdgeOn T' i hU)
  have hInside (x : X) (i : Fin d) : edge i x = x ∨ R x (edge i x) := by
    by_cases hi : i.val < (T x).card
    · right
      have hj := ((enum (T x)) (⟨i.val, hi⟩ : Fin (T x).card)).property
      simpa only [edge, edgeOn, dif_pos hi] using ((hT x _).mp hj).1
    · exact Or.inl (by simp only [edge, edgeOn, dif_neg hi])
  have hCovers (x y : X) (hxy : R x y) : ∃ i : Fin d, edge i x = y := by
    obtain ⟨j, hj⟩ := hCover x y hxy
    let U := Finset.univ.filter (fun i : Fin n => f i x = y)
    have hU : U.Nonempty := ⟨j, by simpa [U] using hj⟩
    let k := U.min' hU
    have hk : f k x = y := (Finset.mem_filter.mp (U.min'_mem hU)).2
    have hkT : k ∈ T x := by
      refine (hT x k).mpr ⟨hk ▸ hxy, ?_⟩
      intro l hl he
      have hL : l ∈ U := by simp [U, he.trans hk]
      exact (not_lt_of_ge (U.min'_le _ hL)) hl
    obtain ⟨i, hi⟩ := (enum (T x)).surjective ⟨k, hkT⟩
    refine ⟨⟨i.val, i.isLt.trans_le (hCard x)⟩, ?_⟩
    have hEq := congrArg Subtype.val hi
    simpa only [edge, edgeOn, dif_pos i.isLt, Fin.eta, hEq] using hk
  have hSymm : LocalHirschHyperfinite.FiniteNeighborColoring.Symmetric edge := by
    intro i x hne
    exact hCovers _ _ (hs ((hInside x i).resolve_left hne))
  obtain ⟨c, hc, hProp⟩ := exists_borel_greedy_coloring edge hEdge hSymm
  refine ⟨c, hc, fun x y hn hxy => ?_⟩
  obtain ⟨i, rfl⟩ := hCovers x y hxy
  exact hProp i x (Ne.symm hn)

end MetabelianHyperfinite.Cut
