import MetabelianProof.RecursiveCharges

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

variable {X : Type*}

/-- A separation is permanent once either point has been assigned. -/
def marked (R : Row X) (x y : X) : Prop :=
  (R.assigned x ∨ R.assigned y) ∧ ¬R.rel x y

/-- A carrier is spent for a pair once it merges two distinct assigned input classes. -/
def spent (input carrier : Row X) (x y : X) : Prop :=
  input.assigned x ∧ input.assigned y ∧ ¬input.rel x y ∧ carrier.rel x y

theorem marked_mono {R S : Row X} (h : R.Frozen S) {x y : X} :
    marked R x y → marked S x y := by
  rintro ⟨hx | hy, hn⟩
  · exact ⟨Or.inl (h.assigned_mono hx), fun hxy => hn (h.2 hx hxy)⟩
  · exact ⟨Or.inr (h.assigned_mono hy), fun hxy => hn (R.symm (h.2 hy (S.symm hxy)))⟩

theorem spent_mono {I I' C C' : Row X} (hI : I.Frozen I') (hC : C.rel ≤ C'.rel)
    {x y : X} :
    spent I C x y → spent I' C' x y := by
  rintro ⟨hx, hy, hIxy, hCxy⟩
  exact ⟨hI.assigned_mono hx, hI.assigned_mono hy, fun h => hIxy (hI.2 hx h), hC _ _ hCxy⟩

theorem countTrue_mono {I : Type*} [Fintype I] {P Q : I → Prop}
    (h : ∀ i, P i → Q i) : countTrue P ≤ countTrue Q := by
  classical
  exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    h i (Finset.mem_filter.mp hi).2⟩)

theorem countTrue_partition {I : Type*} [Fintype I] {P Q : I → Prop}
    (h : ∀ i, P i → Q i) :
    countTrue Q = countTrue P + countTrue (fun i => Q i ∧ ¬P i) := by
  classical
  simp only [countTrue, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : P i
  · simp [hi, h i hi]
  · simp [hi]

theorem absent_of_new_mark {R S : Row X} {x y : X}
    (h : marked (R.append S) x y) (hOld : ¬marked R x y) :
    ¬R.assigned x ∧ ¬R.assigned y := by
  have hno : ¬R.rel x y := fun hxy => h.2 (Or.inl hxy)
  exact ⟨fun hx => hOld ⟨Or.inl hx, hno⟩, fun hy => hOld ⟨Or.inr hy, hno⟩⟩

theorem marked_new_row {R S : Row X} {x y : X}
    (h : marked (R.append S) x y) (hOld : ¬marked R x y) :
    marked S x y := by
  obtain ⟨hx, hy⟩ := absent_of_new_mark h hOld
  refine ⟨?_, fun hxy => h.2 (Or.inr ⟨hx, hy, hxy⟩)⟩
  rcases h.1 with hX | hY
  · exact Or.inl (((R.assigned_append S x).mp hX).resolve_left hx)
  · exact Or.inr (((R.assigned_append S y).mp hY).resolve_left hy)

/-- Pointwise charging across one trial. Both the marked and spent counts
are persistent under insertion of whole input classes. -/
theorem trial_preserves_charge {c q : ℕ} {B : X → X → Prop}
    (T : Trial B c q) (out : Fin q → Row X) (input : Fin c → Row X)
    (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    (hInput : ∀ j, (input j).rel ≤ (T.carrier j).rel)
    (hDom : ∀ j x, (T.carrier j).assigned x ↔ (input j).assigned x)
    {x y : X} (hxy : B x y)
    (hOld : countTrue (fun i => marked (out i) x y) ≤
      countTrue (fun j => spent (input j) (T.carrier j) x y)) :
    countTrue (fun i => marked ((out i).append (T.output i)) x y) ≤
      countTrue (fun j => spent (input j) (T.merged j) x y) := by
  have hm : ∀ i, marked (out i) x y → marked ((out i).append (T.output i)) x y :=
    fun i => marked_mono ((out i).frozen_append (T.output i))
  have hs : ∀ j, spent (input j) (T.carrier j) x y → spent (input j) (T.merged j) x y :=
    fun j => spent_mono (Row.Frozen.refl _) (T.le_merged j)
  have hNew : countTrue (fun i =>
      marked ((out i).append (T.output i)) x y ∧ ¬marked (out i) x y) ≤
    countTrue (fun j => spent (input j) (T.merged j) x y ∧
      ¬spent (input j) (T.carrier j) x y) := by
    apply countTrue_le_of_pick (W := fun i j => boundary (T.W j i.val) x y)
    · intro i hi
      have hi' := marked_new_row hi.1 hi.2
      obtain ⟨j, hj⟩ := boundary_of_assigned_split (fun j => T.coherent j _ i.isLt.le)
        hi'.1 hi'.2
      obtain ⟨hX, hY⟩ := T.assigned_pair_of_boundary hSym hxy j i hj
      have hN := T.not_related_of_boundary j i hj
      have hSpent : spent (input j) (T.merged j) x y :=
        ⟨(hDom j x).mp hX, (hDom j y).mp hY, fun h => hN (hInput j x y h),
          T.merged_pair_of_boundary hB hSym hxy j i hj⟩
      exact ⟨j, ⟨hSpent, fun h => hN h.2.2.2⟩, hj⟩
    · exact fun i i' j => T.boundary_unique hB hSym hxy j i i'
  rw [countTrue_partition hm, countTrue_partition hs]
  exact Nat.add_le_add hOld hNew

end MetabelianHyperfinite.Recursive
