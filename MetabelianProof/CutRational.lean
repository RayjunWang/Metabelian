import MetabelianProof.CutProjection
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set TensorProduct
open scoped BigOperators

/-- Rationalization of an abelian group. -/
abbrev Rationalized (A : Type*) [AddCommGroup A] :=
  ℚ ⊗[ℤ] A

/-- The natural additive map into the rationalization. -/
def rationalize (A : Type*) [AddCommGroup A] : A →+ Rationalized A :=
  (TensorProduct.mk ℤ ℚ A 1).toAddMonoidHom

/-- Vanishing in a rationalization is equivalent to an integer torsion
witness. This is the localization argument from the Local Hirsch project. -/
theorem rationalize_eq_zero_iff {A : Type*} [AddCommGroup A] (a : A) :
    rationalize A a = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • a = 0 := by
  let t := TensorProduct.mk ℤ ℚ A 1
  let S := nonZeroDivisors ℤ
  haveI : IsLocalizedModule S t := IsLocalization.tensorProduct_isLocalizedModule S ℚ
  change t a = 0 ↔ _
  rw [IsLocalizedModule.eq_zero_iff S t]
  constructor
  · rintro ⟨s, hs⟩
    have hs' : (s : ℤ) ≠ 0 := nonZeroDivisors.ne_zero s.property
    change (s : ℤ) • a = 0 at hs
    refine ⟨(s : ℤ).natAbs, Nat.pos_of_ne_zero (fun h => hs' (Int.natAbs_eq_zero.mp h)), ?_⟩
    rcases Int.natAbs_eq (s : ℤ) with h | h
    · rw [h] at hs
      simpa only [natCast_zsmul] using hs
    · rw [h, neg_smul, natCast_zsmul, neg_eq_zero] at hs
      exact hs
  · rintro ⟨n, hn, ha⟩
    have hne : (n : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hne⟩, ?_⟩
    change (n : ℤ) • a = 0
    simpa only [natCast_zsmul] using ha

theorem baseChange_rationalize {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B) (x : A) :
    f.baseChange ℚ (rationalize A x) = rationalize B (f x) := by
  exact f.baseChange_tmul 1 x

/-- A point of an integer group is in the rational span of a subgroup
exactly when a positive multiple lies in the subgroup. -/
theorem rationalize_mem_span_iff {A : Type*} [AddCommGroup A] (K : AddSubgroup A) (a : A) :
    rationalize A a ∈ Submodule.span ℚ (rationalize A '' (K : Set A)) ↔
      ∃ n : ℕ, 0 < n ∧ n • a ∈ K := by
  set Q := K.toIntSubmodule with hQ
  let f := Q.mkQ.baseChange ℚ
  constructor
  · intro h
    have hle : Submodule.span ℚ (rationalize A '' (K : Set A)) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨z, hz, rfl⟩
      have hz' : Q.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr hz
      apply LinearMap.mem_ker.mpr
      change Q.mkQ.baseChange ℚ (rationalize A z) = 0
      rw [baseChange_rationalize, hz', map_zero]
    have hzero : rationalize (A ⧸ Q) (Q.mkQ a) = 0 := by
      rw [← baseChange_rationalize]
      exact LinearMap.mem_ker.mp (hle h)
    obtain ⟨n, hn, h⟩ := (rationalize_eq_zero_iff _).mp hzero
    refine ⟨n, hn, (Submodule.Quotient.mk_eq_zero Q).mp ?_⟩
    rw [← Q.mkQ_apply, map_nsmul]
    exact h
  · rintro ⟨n, hn, h⟩
    have hz : rationalize A (n • a) ∈ Submodule.span ℚ (rationalize A '' (K : Set A)) :=
      Submodule.subset_span ⟨n • a, h, rfl⟩
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at hz
    exact (Submodule.smul_mem_iff _ (by exact_mod_cast hn.ne')).mp hz

/-- A finitely generated abelian group has finite rationalization rank. -/
theorem finite_rationalized (A : Type*) [AddCommGroup A] [AddGroup.FG A] :
    Module.Finite ℚ (Rationalized A) := by
  haveI : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  infer_instance

/-- A homomorphism from a finitely generated abelian group into finitely many
rational coordinates becomes integral after one common scaling. -/
theorem exists_integral_scaling {A I : Type*} [AddCommGroup A] [AddGroup.FG A] [Fintype I]
    (f : A →+ (I → ℚ)) :
    ∃ (m : ℕ), 0 < m ∧ ∃ F : A →+ (I → ℤ),
      ∀ a i, (F a i : ℚ) = (m : ℚ) * f a i := by
  classical
  have fg : (⊤ : AddSubgroup A).FG := AddGroup.fg_def.mp inferInstance
  obtain ⟨T, hT⟩ := fg
  let m := ∏ q ∈ T ×ˢ (Finset.univ : Finset I), (f q.1 q.2).den
  have hm : 0 < m := Finset.prod_pos (by intro q _; exact (f q.1 q.2).den_pos)
  let K : AddSubgroup A := {
    carrier := {a | ∀ i, ∃ z : ℤ, (z : ℚ) = (m : ℚ) * f a i}
    add_mem' := by
      rintro a b ha hb i
      obtain ⟨u, hu⟩ := ha i
      obtain ⟨v, hv⟩ := hb i
      exact ⟨u + v, by simp only [Int.cast_add, hu, hv, map_add, Pi.add_apply, mul_add]⟩
    zero_mem' := by intro i; exact ⟨0, by simp⟩
    neg_mem' := by
      rintro a ha i
      obtain ⟨u, hu⟩ := ha i
      exact ⟨-u, by simp only [Int.cast_neg, hu, map_neg, Pi.neg_apply, mul_neg]⟩ }
  have hTK : (T : Set A) ⊆ K := by
    intro a ha i
    let q := f a i
    have hD : q.den ∣ m := by
      have hai : (a, i) ∈ T ×ˢ (Finset.univ : Finset I) :=
        Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩
      exact Finset.dvd_prod_of_mem (fun e : A × I => (f e.1 e.2).den) hai
    obtain ⟨r, hr⟩ := hD
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hqd : q * (q.den : ℚ) = (q.num : ℚ) := (eq_div_iff hden).mp q.num_div_den.symm
    refine ⟨(r : ℤ) * q.num, ?_⟩
    change (((r : ℤ) * q.num : ℤ) : ℚ) = (m : ℚ) * q
    rw [Int.cast_mul, Int.cast_natCast, hr, Nat.cast_mul, ← hqd]
    calc
      (r : ℚ) * (q * (q.den : ℚ)) = q * ((r : ℚ) * (q.den : ℚ)) := mul_left_comm ..
      _ = q * ((q.den : ℚ) * (r : ℚ)) := by rw [mul_comm (r : ℚ) (q.den : ℚ)]
      _ = ((q.den : ℚ) * (r : ℚ)) * q := mul_comm ..
  have hK : (⊤ : AddSubgroup A) ≤ K := by
    rw [← hT, AddSubgroup.closure_le]
    exact hTK
  have ex (a : A) (i : I) : ∃ z : ℤ, (z : ℚ) = (m : ℚ) * f a i :=
    (hK (AddSubgroup.mem_top a)) i
  choose F hF using ex
  let g : A →+ (I → ℤ) := {
    toFun := F
    map_zero' := by
      funext i
      apply Int.cast_injective (α := ℚ)
      simpa only [hF, map_zero, Pi.zero_apply, mul_zero, Int.cast_zero]
    map_add' a b := by
      funext i
      apply Int.cast_injective (α := ℚ)
      simp only [Pi.add_apply, Int.cast_add, hF, map_add, mul_add] }
  exact ⟨m, hm, g, hF⟩

end MetabelianHyperfinite.Cut
