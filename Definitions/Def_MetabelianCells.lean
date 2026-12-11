import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Arithmetic

set_option autoImplicit false

namespace MetabelianHyperfinite

/-- A move realized by one of the labels in `C`. -/
def moveRel {G X : Type*} [SMul G X] (C : Set G) (x y : X) : Prop :=
  ∃ g ∈ C, g • x = y

/-- A Borel finite-class equivalence relation on a Borel subset, with each
class contained in an orbit of the ambient action. -/
structure CellFamily (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X] where
  support : Set X
  rel : X → X → Prop
  measurable_support : MeasurableSet support
  measurable_rel : MeasurableSet {p : X × X | rel p.1 p.2}
  endpoints_mem : ∀ ⦃x y⦄, rel x y → x ∈ support ∧ y ∈ support
  refl : ∀ ⦃x⦄, x ∈ support → rel x x
  symm : ∀ ⦃x y⦄, rel x y → rel y x
  trans : ∀ ⦃x y z⦄, rel x y → rel y z → rel x z
  finite_class : ∀ x, {y | rel x y}.Finite
  within_orbit : ∀ ⦃x y⦄, rel x y → moveRel (Set.univ : Set G) x y

/-- No test pair joins distinct cells of this family. -/
def CellFamily.Separated {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (F : CellFamily G X) (T : X → X → Prop) : Prop :=
  ∀ ⦃x y⦄, x ∈ F.support → y ∈ F.support → T x y → F.rel x y

/-- A proper integer-valued group length with at most exponential ball growth. -/
structure ProperIntegerLength (G : Type*) [Group G] where
  len : G → ℕ
  len_one : len 1 = 0
  len_inv : ∀ g, len g⁻¹ = len g
  len_mul : ∀ g h, len (g * h) ≤ len g + len h
  finite_ball : ∀ r : ℕ, {g | len g ≤ r}.Finite
  exponential_ball : ∃ K : ℕ, 1 ≤ K ∧ ∀ r : ℕ, {g | len g ≤ r}.encard ≤ K ^ (r + 1)

/-- The closed ball about the identity. -/
def ProperIntegerLength.ball {G : Type*} [Group G] (L : ProperIntegerLength G)
    (r : ℕ) : Set G :=
  {g | L.len g ≤ r}

/-- The dimension over the rationals of the rationalized abelianization.
For the abelian groups in the cover lemmas this is their rational rank. -/
noncomputable def abelianRank (A : Type*) [Group A] : ℕ :=
  Module.finrank ℚ (TensorProduct ℤ ℚ (Additive (Abelianization A)))

end MetabelianHyperfinite
