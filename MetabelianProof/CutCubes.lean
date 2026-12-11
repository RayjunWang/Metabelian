import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

/-- A half-open integral cube enlarged in each direction. -/
def InCube {I : Type*} (side margin : ℕ) (c q : I → ℤ) : Prop :=
  ∀ i, (side : ℤ) * c i - (margin : ℤ) ≤ q i ∧
    q i < (side : ℤ) * (c i + 1) + (margin : ℤ)

/-- Pointwise distance in the maximum norm. This definition includes the empty
coordinate set without needing a separate convention for its maximum. -/
def Close {I : Type*} (r : ℕ) (x y : I → ℤ) : Prop :=
  ∀ i, |x i - y i| ≤ (r : ℤ)

/-- The cube coordinate at a positive mesh size. -/
def cubeOf {I : Type*} (side : ℕ) (q : I → ℤ) : I → ℤ :=
  fun i => q i / (side : ℤ)

/-- Two cubes have the same parity when their coordinate indices agree modulo two. -/
def SameParity {I : Type*} (c c' : I → ℤ) : Prop :=
  ∀ i, c i % 2 = c' i % 2

theorem inCube_cubeOf {I : Type*} {p : ℕ} (hp : 0 < p) (q : I → ℤ) :
    InCube p 0 (cubeOf p q) q := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  intro i
  have hmod := Int.emod_nonneg (q i) (ne_of_gt hp')
  have hlt := Int.emod_lt_of_pos (q i) hp'
  have he := Int.emod_add_mul_ediv (q i) (p : ℤ)
  change p * (q i / p) - 0 ≤ q i ∧ q i < p * (q i / p + 1) + 0
  rw [mul_add, mul_one]
  constructor <;> omega

theorem close_symm {I : Type*} {r : ℕ} {x y : I → ℤ} (h : Close r x y) :
    Close r y x := by
  intro i
  rw [abs_sub_comm]
  exact h i

theorem inCube_enlarge {I : Type*} {p e r : ℕ} {c x y : I → ℤ}
    (hx : InCube p e c x) (hxy : Close r x y) :
    InCube p (e + r) c y := by
  intro i
  have h := abs_le.mp (hxy i)
  have hc := hx i
  push_cast
  constructor <;> omega

theorem close_of_sameCube {I : Type*} {p e : ℕ} {c x y : I → ℤ}
    (hx : InCube p e c x) (hy : InCube p e c y) :
    Close (p + 2 * e) x y := by
  intro i
  have hx' := hx i
  have hy' := hy i
  apply abs_le.mpr
  push_cast
  rw [mul_add, mul_one] at hx' hy'
  constructor <;> omega

private theorem impossible_inCube_gap {p e r : ℕ} {c c' x y : ℤ}
    (hr : 2 * e + r < p)
    (hgap : c + 2 ≤ c')
    (hx : x < (p : ℤ) * (c + 1) + (e : ℤ))
    (hy : (p : ℤ) * c' - (e : ℤ) ≤ y)
    (hxy : |x - y| ≤ (r : ℤ)) : False := by
  have h := mul_le_mul_of_nonneg_left hgap (Int.natCast_nonneg p)
  have hr' : (2 : ℤ) * e + r < p := by exact_mod_cast hr
  have hh := (abs_le.mp hxy).1
  rw [mul_add, mul_one] at hx
  rw [mul_add] at h
  omega

/-- Points in distinct enlarged cubes of one parity are farther apart than
the margin between the cubes. -/
theorem cube_eq_of_close_of_sameParity {I : Type*} {p e r : ℕ} {c c' x y : I → ℤ}
    (hMargin : 2 * e + r < p) (hx : InCube p e c x) (hy : InCube p e c' y)
    (hParity : SameParity c c') (hxy : Close r x y) : c = c' := by
  funext i
  by_contra hNe
  have hi := hParity i
  rcases lt_or_gt_of_ne hNe with hlt | hgt
  · exact impossible_inCube_gap hMargin (by omega) (hx i).2 (hy i).1 (hxy i)
  · exact impossible_inCube_gap hMargin (by omega) (hy i).2 (hx i).1 ((close_symm hxy) i)

end MetabelianHyperfinite.Cut
