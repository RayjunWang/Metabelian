import MetabelianProof.CutBorel

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set LocalHirschHyperfinite

variable {G X J : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- Combine two Borel cell families whose domains are disjoint. -/
def overlay (F H : CellFamily G X) (hDisj : Disjoint F.support H.support) : CellFamily G X where
  support := F.support ∪ H.support
  rel x y := F.rel x y ∨ H.rel x y
  measurable_support := F.measurable_support.union H.measurable_support
  measurable_rel := F.measurable_rel.union H.measurable_rel
  endpoints_mem := by
    intro x y hxy
    rcases hxy with h | h
    · have hxy := F.endpoints_mem h
      exact ⟨Or.inl hxy.1, Or.inl hxy.2⟩
    · have hxy := H.endpoints_mem h
      exact ⟨Or.inr hxy.1, Or.inr hxy.2⟩
  refl := by
    rintro x (h | h)
    · exact Or.inl (F.refl h)
    · exact Or.inr (H.refl h)
  symm := by
    rintro x y (h | h)
    · exact Or.inl (F.symm h)
    · exact Or.inr (H.symm h)
  trans := by
    rintro x y z (h | h) (h' | h')
    · exact Or.inl (F.trans h h')
    · exact False.elim (Set.disjoint_left.mp hDisj (F.endpoints_mem h).2 (H.endpoints_mem h').1)
    · exact False.elim (Set.disjoint_left.mp hDisj (F.endpoints_mem h').1 (H.endpoints_mem h).2)
    · exact Or.inr (H.trans h h')
  finite_class := fun x => (F.finite_class x).union (H.finite_class x)
  within_orbit := by
    rintro x y (h | h)
    · exact F.within_orbit h
    · exact H.within_orbit h

/-- Inverse images of the support under the test labels. Symmetric labels
give the union of translates used in the cutting argument. -/
def translated (S : J → G) (U : Set X) : Set X := {x | ∃ j, S j • x ∈ U}

theorem translated_overlay (S : J → G) (F H : CellFamily G X) (hDisj) :
    translated S (overlay F H hDisj).support = translated S F.support ∪ translated S H.support := by
  ext x
  simp only [translated, overlay, Set.mem_ofPred_eq, Set.mem_union, exists_or]

theorem subset_translated {S : J → G} (j : J) (hId : S j = 1) (U : Set X) :
    U ⊆ translated S U := by
  intro x hx
  exact ⟨j, by rwa [hId, one_smul]⟩

theorem disjoint_translated_of_avoids {S : J → G} {U V : Set X}
    (hInv : ∀ j, ∃ k, S k = (S j)⁻¹)
    (hAvoid : Disjoint (translated S U) V) :
    Disjoint U (translated S V) := by
  rw [Set.disjoint_left] at hAvoid ⊢
  rintro x hx ⟨j, hj⟩
  obtain ⟨k, hk⟩ := hInv j
  exact hAvoid ⟨k, by rwa [hk, inv_smul_smul]⟩ hj

theorem overlay_separated {S : Finset G} {F H : CellFamily G X} {hDisj}
    (hF : F.Separated (moveRel (S : Set G)))
    (hH : H.Separated (moveRel (S : Set G)))
    (hCross : ∀ ⦃x y⦄, x ∈ F.support → y ∈ H.support → ¬ moveRel (S : Set G) x y)
    (hInv : ∀ g ∈ S, g⁻¹ ∈ S) :
    (overlay F H hDisj).Separated (moveRel (S : Set G)) := by
  rintro x y (hx | hx) (hy | hy) hxy
  · exact Or.inl (hF hx hy hxy)
  · exact False.elim (hCross hx hy hxy)
  · obtain ⟨g, hg, rfl⟩ := hxy
    exact False.elim (hCross hy hx ⟨g⁻¹, hInv g hg, inv_smul_smul _ _⟩)
  · exact Or.inr (hH hx hy hxy)

theorem overlay_move [DecidableEq G] {F H : CellFamily G X} {hDisj} {B C : Finset G}
    (hF : ∀ ⦃x y⦄, F.rel x y → moveRel (B : Set G) x y)
    (hH : ∀ ⦃x y⦄, H.rel x y → moveRel (C : Set G) x y)
    {x y : X} (h : (overlay F H hDisj).rel x y) :
    moveRel ((B ∪ C : Finset G) : Set G) x y := by
  rcases h with h | h
  · obtain ⟨g, hg, he⟩ := hF h
    exact ⟨g, Finset.mem_union_left _ hg, he⟩
  · obtain ⟨g, hg, he⟩ := hH h
    exact ⟨g, Finset.mem_union_right _ hg, he⟩

end MetabelianHyperfinite.Cut
