import MetabelianProof.CoverPullback
import MetabelianProof.CoverSlots
import MetabelianProof.CoreStageBorel

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set LocalHirschHyperfinite PaletteWord

variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
variable [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]
variable {A : Subgroup G} [A.Normal] [IsMulCommutative A] [IsMulCommutative (G ⧸ A)]

/-- The finite-grid cutting input used by the cover construction. -/
def HasAbelianCut (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X]
    (A : Subgroup G) [A.Normal] : Prop :=
  ∀ (Qm P : Subgroup (G ⧸ A)), Qm.FG → P ≤ Qm →
  ∀ (D : Subgroup G), D.FG → D ≤ A →
  ∀ (J S : Finset G), 1 ∈ J → (∀ g ∈ J, g⁻¹ ∈ J) → (∀ g ∈ J, g ∈ D) →
    1 ∈ S → (∀ g ∈ S, g⁻¹ ∈ S) → (∀ g ∈ S, QuotientGroup.mk' A g ∈ Qm) →
  ∀ (Y : Set X), MeasurableSet Y →
    (∀ x ∈ Y, Qm ⊓ (MulAction.stabilizer G x).map (QuotientGroup.mk' A) = P) →
  ∀ (L₀ : Finset G), (∀ g ∈ L₀, g ∈ A) →
    (∀ s ∈ S, ∀ t ∈ S, QuotientGroup.mk' A (s*t) ∈ P → ∀ y ∈ Y, moveRel (L₀ : Set G) y ((s*t) • y)) →
  ∃ (F : Fin (2 ^ abelianRank D) → CellFamily G X) (L : Finset G) (N : ℕ),
    (∀ g ∈ L, g ∈ A) ∧
    (∀ i, (F i).support ⊆ Y ∧ (F i).Separated (moveRel (S : Set G)) ∧
      ∀ x y, (F i).rel x y → moveRel (L : Set G) x y) ∧
    let R := Y \ (⋃ i, (F i).support)
    ∀ x ∈ R,
      let C := {y : X | y ∈ R ∧ Relation.ReflTransGen
        (fun z w : X => z ∈ R ∧ w ∈ R ∧ moveRel (J : Set G) z w) x y}
      C.Finite ∧ C.ncard ≤ N

theorem boundedLabels_of_finite_moves (L : ProperIntegerLength G) (h : X → ℕ)
    (C : Set G) {S : Set G} (hS : S.Finite) (hSC : S ⊆ C) (F : CellFamily G X)
    (hF : F.rel ≤ moveRel S) : HasBoundedLabels L h C F.rel := by
  classical
  have bound (g : G) (hg : g ∈ S) : L.len g ≤ hS.toFinset.sup L.len :=
    Finset.le_sup (hS.mem_toFinset.mpr hg)
  refine ⟨fun _ => hS.toFinset.sup L.len,monotone_const,fun x y hxy => ?_⟩
  obtain ⟨g,hg,he⟩ := hF x y hxy
  obtain ⟨k,hk,hf⟩ := hF y x (F.symm hxy)
  exact ⟨⟨g,hSC hg,he,bound g hg⟩,⟨k,hSC hk,hf,bound k hk⟩⟩

variable {Γ : Type*}

variable (Q : QuotientStages G A)

/-- Pull the cut families back to their roots and retain the bound on the
surviving horizontal components. -/
theorem cover_cut (cut : HasAbelianCut G X A) (L : ProperIntegerLength G)
    (m : ℕ) (P : {P : Subgroup (G ⧸ A) // P ≤ Q.stage m})
    (H : Subgroup G) (hH : H.FG) (hHA : H ≤ A)
    (B : Finset G) (hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) (hBH : ∀ g ∈ B, g ∈ H) (a : ℕ)
    (U : Set X) (hU : MeasurableSet U) (V : Finset Γ) (hV : V.Nonempty) (σ : Γ → G)
    (hσ : ∀ v ∈ V, σ v ∈ Q.ambient m)
    (S₀ : Finset G) (hS₁ : 1 ∈ S₀) (hSinv : ∀ g ∈ S₀, g⁻¹ ∈ S₀)
    (hSQ : ∀ g ∈ S₀, g ∈ Q.ambient m)
    (hP : ∀ x ∈ U, Q.projectedStabilizer m x = P)
    (L₀ : Finset G) (hL₀ : ∀ g ∈ L₀, g ∈ A)
    (hFix : ∀ s ∈ stackedTestLabels V σ (S₀ : Set G), ∀ t ∈ stackedTestLabels V σ (S₀ : Set G),
      QuotientGroup.mk' A (s*t) ∈ P.val → ∀ y ∈ slotImage U V σ, moveRel (L₀ : Set G) y ((s*t) • y)) :
    ∃ (aux : Fin (2 ^ abelianRank H) → CellFamily G X) (Z : Set X) (b : ℕ),
      (∀ i, (aux i).support ⊆ U ∧ (aux i).Separated (moveRel (S₀ : Set G)) ∧
        HasBoundedLabels L (Q.height L m) (Q.ambient m : Set G) (aux i).rel) ∧
      (∀ x ∈ U, (∀ i, x ∉ (aux i).support) → ∀ v ∈ V, σ v • x ∈ Z) ∧
      (wordNear B hB).boundComp Z a b := by
  classical
  let Y := slotImage U V σ
  let S := (stackedTestLabels_finite V σ S₀.finite_toSet).toFinset
  have hS (g : G) : g ∈ S ↔ g ∈ stackedTestLabels V σ (S₀ : Set G) := Set.Finite.mem_toFinset _
  have hS₀ : (1 : G) ∈ S := by
    obtain ⟨v,hv⟩ := hV
    exact (hS 1).mpr ⟨v,hv,v,hv,1,hS₁,by simp⟩
  have hSi (g : G) (hg : g ∈ S) : g⁻¹ ∈ S := by
    obtain ⟨v,hv,w,hw,s,hs,rfl⟩ := (hS g).mp hg
    exact (hS _).mpr ⟨w,hw,v,hv,s⁻¹,hSinv s hs,by simp [mul_assoc]⟩
  have hSQ' (g : G) (hg : g ∈ S) : QuotientGroup.mk' A g ∈ Q.stage m := by
    obtain ⟨v,hv,w,hw,s,hs,rfl⟩ := (hS g).mp hg
    exact (Q.ambient m).mul_mem ((Q.ambient m).mul_mem (hσ v hv) (hSQ s hs)) ((Q.ambient m).inv_mem (hσ w hw))
  have hPY (x : X) (hx : x ∈ Y) :
      Q.stage m ⊓ (MulAction.stabilizer G x).map (QuotientGroup.mk' A) = P.val := by
    obtain ⟨y,hy,v,_,rfl⟩ := hx
    exact congrArg Subtype.val ((Q.projectedStabilizer_smul' m y (σ v)).trans (hP y hy))
  let J := ball B a
  have hJ (g : G) : g ∈ J ↔ IsWord B a g := mem_ball B a g
  obtain ⟨Fc,T,N,hT,hFc,hBound⟩ := cut (Q.stage m) P.val (Q.finitelyGenerated m) P.property
    H hH hHA J S ((hJ 1).mpr (word_one _ _))
    (fun g hg => (hJ _).mpr (word_inv hB ((hJ _).mp hg)))
    (fun g hg => word_mem_subgroup H hBH ((hJ _).mp hg))
    hS₀ hSi hSQ' Y (measurableSet_slotImage hU V σ) hPY L₀ hL₀
    (fun s hs t ht hp => hFix s ((hS _).mp hs) t ((hS _).mp ht) hp)
  have ht (i : Fin (2 ^ abelianRank H)) : (Fc i).Separated (moveRel (stackedTestLabels V σ (S₀ : Set G))) := by
    intro x y hx hy hxy
    apply (hFc i).2.1 hx hy
    exact moveRel_subset (fun _ hg => (hS _).mpr hg) _ _ hxy
  let aux i := CellFamily.pullbackFinite U hU V σ (S₀ : Set G) hS₁ (Fc i) (ht i)
  let Z := Y \ (⋃ i, (Fc i).support)
  let D := wordNear B hB (X := X)
  refine ⟨aux,Z,a*N,?_,?_,?_⟩
  · intro i
    refine ⟨fun _ hx => hx.1,CellFamily.pullbackFinite_separated U hU V σ _ hS₁ _ (ht i),?_⟩
    refine boundedLabels_of_finite_moves L (Q.height L m) _ (pulledLabels_finite V σ T.finite_toSet)
      ?_ (aux i) ?_
    · rintro _ ⟨v,hv,w,hw,g,hg,rfl⟩
      exact (Q.ambient m).mul_mem ((Q.ambient m).mul_mem ((Q.ambient m).inv_mem (hσ v hv))
        (Q.kernel_le_ambient m (hT g hg))) (hσ w hw)
    · exact CellFamily.pullbackFinite_moveRel U hU V σ _ hS₁ _ (ht i) ((hFc i).2.2)
  · intro x hx hn v hv
    refine ⟨mem_slotImage hv hx,?_⟩
    intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact hn i ⟨hx,v,hv,hi⟩
  · apply D.boundComp_of_small
    intro x
    by_cases hx : x ∈ Z
    · obtain ⟨hFin,hCard⟩ := hBound x hx
      have hGraph : D.edge a Z = (fun z w : X => z ∈ Z ∧ w ∈ Z ∧ moveRel (J : Set G) z w) := by
        funext z w
        rfl
      refine ⟨hFin.toFinset,(ncard_eq_toFinset_card _ hFin) ▸ hCard,?_⟩
      intro y hxy
      exact hFin.mem_toFinset.mpr ⟨D.comp_end hxy, hGraph ▸ hxy.2⟩
    · exact ⟨∅,by simp,fun y hxy => (hx (D.comp_start hxy)).elim⟩

end MetabelianHyperfinite
