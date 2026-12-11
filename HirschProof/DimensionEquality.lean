import HirschProof.FiniteComponentColoring

set_option autoImplicit false

namespace LocalHirschHyperfinite
open Set

variable {X : Type*} [MeasurableSpace X] (D : BorelNear X)

private theorem union_attach {A B : Set X} {r a b : ℕ}
    (hA : D.boundComp A r a) (hB : D.boundComp B (r+a+r) b)
    {x y : X} (hx : x ∈ B) (h : D.comp r (A∪B) x y) :
    D.near (b+r+a) x y := by
  have haux {z : X} (p : Relation.ReflTransGen (D.edge r (A∪B)) x z) :
      D.comp (r+a+r) B x z ∨ ∃ u v, D.comp (r+a+r) B x u ∧
        D.near r u v ∧ D.comp r A v z := by
    induction p with
    | refl => exact Or.inl (D.comp_refl hx)
    | @tail y z p e ih =>
      have hyz := e.2.2
      by_cases hzB : z ∈ B
      · left
        rcases ih with hxy|⟨u,v,hxu,huv,hvy⟩
        · exact D.comp_trans hxy (D.comp_single (D.comp_end hxy) hzB
            (D.mono (by omega) hyz))
        · exact D.comp_trans hxu (D.comp_single (D.comp_end hxu) hzB
            (D.triangle (D.triangle huv (hA hvy)) hyz))
      · right
        have hzA : z ∈ A := e.2.1.resolve_right hzB
        rcases ih with hxy|⟨u,v,hxu,huv,hvy⟩
        · exact ⟨y,z,hxy,hyz,D.comp_refl hzA⟩
        · exact ⟨u,v,hxu,huv,D.comp_trans hvy (D.comp_single (D.comp_end hvy) hzA hyz)⟩
  rcases haux h.2 with hB' | ⟨u,v,hxu,huv,hvy⟩
  · exact D.mono (by omega) (hB hB')
  · exact D.triangle (D.triangle (hB hxu) huv) (hA hvy)

/-- Glue two bounded-component sets, separating the second set at the
larger scale needed to carry bridges through the first. -/
theorem BorelNear.boundComp_union_larger_scale {A B : Set X} {r a b : ℕ}
    (hA : D.boundComp A r a) (hB : D.boundComp B (r+a+r) b) :
    D.boundComp (A∪B) r (2*(b+r+a)) := by
  classical
  intro x y hxy
  by_cases he : ∃ z ∈ B, D.comp r (A∪B) x z
  · obtain ⟨z,hz,hxz⟩ := he
    have hzx := D.comp_symm hxz
    have hx := union_attach D hA hB hz hzx
    have hy := union_attach D hA hB hz (D.comp_trans hzx hxy)
    exact D.mono (by omega) (D.triangle (D.symm _ hx) hy)
  · have hxA : x ∈ A := hxy.1.resolve_right (fun hxB => he ⟨x,hxB,D.comp_refl hxy.1⟩)
    have hxy' : D.comp r A x y := by
      refine ⟨hxA,?_⟩
      have h0 := hxy.1
      have hp := hxy.2
      clear hxy
      induction hp with
      | refl => exact .refl
      | @tail u v h₁ h₂ ih =>
        have hv : v ∈ A := h₂.2.1.resolve_right (fun hvB => he ⟨v,hvB,h0,h₁.tail h₂⟩)
        exact ih.tail ⟨D.comp_end ⟨hxA,ih⟩,hv,h₂.2.2⟩
    exact D.mono (by omega) (hA hxy')

private def HasCover (d r R : ℕ) (A : Set X) : Prop :=
  ∃ U : Fin (d+1) → Set X, (∀ i, U i ⊆ A) ∧ (∀ i, MeasurableSet (U i)) ∧
    (∀ x ∈ A, ∃ i, x ∈ U i) ∧ ∀ i, D.boundComp (U i) r R

private theorem hasCover_empty (d r R : ℕ) : HasCover D d r R (∅ : Set X) :=
  ⟨fun _ => ∅,fun _ => Subset.rfl,fun _ => MeasurableSet.empty,fun _ h => h.elim,by
    intro i x y hxy
    exact hxy.1.elim⟩

private theorem hasCover_union {d r a b : ℕ} {A B : Set X}
    (hA : HasCover D d r a A) (hB : HasCover D d (r+a+r) b B) :
    HasCover D d r (2*(b+r+a)) (A∪B) := by
  obtain ⟨U,hU,hUm,hUall,hUB⟩ := hA
  obtain ⟨V,hV,hVm,hVall,hVB⟩ := hB
  refine ⟨fun i => U i ∪ V i,fun i => union_subset_union (hU i) (hV i),
    fun i => (hUm i).union (hVm i),?_,fun i => D.boundComp_union_larger_scale (hUB i) (hVB i)⟩
  rintro x (hx|hx)
  · obtain ⟨i,hi⟩ := hUall x hx
    exact ⟨i,Or.inl hi⟩
  · obtain ⟨i,hi⟩ := hVall x hx
    exact ⟨i,Or.inr hi⟩

/-- If the dimension is Borel-finite, an ordinary dimension bound is
also a Borel dimension bound. Theorem 4.2 in the form needed here. -/
theorem BorelNear.asdim_of_ordinary_of_borelFinite [StandardBorelSpace X]
    {d d' : ℕ} {A : Set X} (ho : OrdinaryAsdimLE D d A)
    (hb : BorelAsdimLE D d' A) : BorelAsdimLE D d A := by
  classical
  intro r
  choose U R hU hUa hUb using ho
  let m : ℕ → ℕ := Nat.rec 0 (fun _ a => 2*(R (r+a+r)+r+a))
  let T (n : ℕ) := r+m n+r
  let large := (Finset.range (d'+1)).sup T
  obtain ⟨S,B,hS,hSm,hSa,hSb⟩ := hb large
  let W (n : ℕ) := ⋃ i : Fin (d'+1), ⋃ _ : i.val < n, S i
  have hW0 : W 0 = ∅ := by
    ext x
    simp [W]
  have hWsucc {n : ℕ} (hn : n < d'+1) :
      W (n+1) = W n ∪ S ⟨n,hn⟩ := by
    ext x
    simp only [W,mem_iUnion,mem_union]
    constructor
    · rintro ⟨i,hi,hx⟩
      by_cases h : i.val < n
      · exact Or.inl ⟨i,h,hx⟩
      · have hi' : i = ⟨n,hn⟩ := Fin.ext (by simp; omega)
        exact Or.inr (hi' ▸ hx)
    · rintro (⟨i,hi,hx⟩|hx)
      · exact ⟨i,hi.trans (Nat.lt_succ_self n),hx⟩
      · exact ⟨⟨n,hn⟩,Nat.lt_succ_self n,hx⟩
  have hWA : W (d'+1) = A := by
    ext x
    simp only [W,mem_iUnion]
    constructor
    · rintro ⟨i,_,hx⟩
      exact hS i hx
    · intro hx
      obtain ⟨i,hi⟩ := hSa x hx
      exact ⟨i,i.isLt,hi⟩
  have hc (n : ℕ) (hn : n ≤ d'+1) : HasCover D d r (m n) (W n) := by
    induction n with
    | zero =>
      rw [hW0]
      exact hasCover_empty D d r _
    | succ n ih =>
      have hlt : n < d'+1 := hn
      let i : Fin (d'+1) := ⟨n,hlt⟩
      have hT : T n ≤ large := Finset.le_sup (f := T) (Finset.mem_range.mpr hlt)
      have hnew : HasCover D d (T n) (R (T n)) (S i) :=
        D.borel_cover_on_bounded_components (hS i) (hSm i) (hSb i) hT
          (U (T n)) (hUa (T n)) (hUb (T n))
      rw [hWsucc hlt]
      exact hasCover_union D (ih (Nat.le_of_succ_le hn)) hnew
  have ha := hc (d'+1) le_rfl
  rw [hWA] at ha
  obtain ⟨V,hV,hVm,hVa,hVb⟩ := ha
  exact ⟨V,m (d'+1),hV,hVm,hVa,hVb⟩

end LocalHirschHyperfinite
