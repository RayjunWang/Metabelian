import Definitions.Def_MetabelianCovers

set_option autoImplicit false

namespace MetabelianHyperfinite

/-- The two separation tests can be chosen after the two output bounds. The
first family count is fixed for a quotient stage. -/
def StageCoverBound (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X]
    (A : Subgroup G) [A.Normal] (Q : QuotientStages G A)
    (L : ProperIntegerLength G) (firstCount : ℕ → ℕ) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → n ≤ m → ∀ C W : Set G,
    Controlled A (Q.ambient n) C → Controlled A (Q.ambient n) W →
    ∃ C' : Set G, Controlled A (Q.ambient n) C' ∧
      ∃ k : ℕ, 1 ≤ k ∧
        ∀ (P S : X → X → Prop) (U : Set X),
          IsTest (G := G) P → IsTest (G := G) S → MeasurableSet U →
          HasBoundedLabels L (Q.height L m) C P →
          HasBoundedLabels L (Q.height L m) (Q.ambient m : Set G) S →
          (∃ b : ℕ → ℕ, Monotone b ∧ ∀ x ∈ U,
            Q.code n (Q.projectedStabilizer n x) ≤ m ∧
            Q.HasWitness L n W x (b (Q.height L m x))) →
          ∃ (first : Fin (firstCount n) → CellFamily G X)
            (auxiliary : Fin k → CellFamily G X),
            (∀ i, (first i).support ⊆ U ∧ (first i).Separated P ∧
              HasBoundedLabels L (Q.height L m) C' (first i).rel) ∧
            (∀ j, (auxiliary j).support ⊆ U ∧ (auxiliary j).Separated S ∧
              HasBoundedLabels L (Q.height L m) (Q.ambient m : Set G) (auxiliary j).rel) ∧
            ∀ x ∈ U, (∃ i, x ∈ (first i).support) ∨ ∃ j, x ∈ (auxiliary j).support

end MetabelianHyperfinite
