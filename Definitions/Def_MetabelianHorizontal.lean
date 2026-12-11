import Definitions.Def_MetabelianCells
import Mathlib.Order.ConditionallyCompleteLattice.Basic

set_option autoImplicit false

namespace MetabelianHyperfinite

/-- The power tower obtained by starting at one and repeatedly raising two to the previous power. -/
def binaryTower : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ binaryTower n

/-- The number of base-two logarithms required to get to a number at most one. -/
noncomputable def logStar (n : ℕ) : ℕ :=
  sInf {t | n ≤ binaryTower t}

/-- The word ball for the generators of `A` of ambient length at most `R`. -/
def horizontalWordBall {G : Type*} [Group G] (A : Subgroup G)
    (L : ProperIntegerLength G) (R M : ℕ) : Set G :=
  {g | ∃ w : List G, w.length ≤ M ∧ (∀ a ∈ w, a ∈ A ∧ a ∈ L.ball R) ∧ w.prod = g}

end MetabelianHyperfinite
