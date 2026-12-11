import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set

/-- Finitely many subspaces, each of dimension at most `d`, admit a common
linear coordinate map into `d` coordinates that is injective on each. -/
theorem exists_common_coordinates {I k V : Type*} [Finite I] [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (P : I → Submodule k V) (d : ℕ) (hd : ∀ i, Module.finrank k (P i) ≤ d) :
    ∃ f : V →ₗ[k] (Fin d → k), ∀ i, Set.InjOn f (P i : Set V) := by
  classical
  induction d generalizing P with
  | zero =>
      refine ⟨0, ?_⟩
      intro i x hx y hy _
      have hi : P i = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (hd i))
      have hzero : (P i : Set V) = {0} := by simp [hi]
      rw [hzero, Set.mem_singleton_iff] at hx hy
      exact hx.trans hy.symm
  | succ d ih =>
      let T := {i : I // P i ≠ ⊥}
      have hv (i : T) : ∃ v ∈ P i.val, v ≠ 0 := by
        by_contra! h
        apply i.property
        apply bot_unique
        intro x hx
        exact (Submodule.mem_bot k).mpr (h x hx)
      choose v hvm hvn using hv
      obtain ⟨ℓ, hℓ⟩ := Module.exists_dual_forall_apply_ne_zero (K := k) v hvn
      let Q (i : I) : Submodule k V := P i ⊓ LinearMap.ker ℓ
      have hQ (i : I) : Module.finrank k (Q i) ≤ d := by
        by_cases hi : P i = ⊥
        · change Module.finrank k ↥(P i ⊓ LinearMap.ker ℓ) ≤ d
          rw [hi, bot_inf_eq, finrank_bot]
          exact Nat.zero_le _
        · have hlt : Q i < P i := by
            apply lt_of_le_of_ne inf_le_left
            intro hEq
            let j : T := ⟨i, hi⟩
            have hmem : v j ∈ P i ⊓ LinearMap.ker ℓ := by
              rw [hEq]
              exact hvm j
            exact hℓ j (LinearMap.mem_ker.mp hmem.2)
          exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le (hd i))
      obtain ⟨g, hg⟩ := ih Q hQ
      let f : V →ₗ[k] (Fin (d + 1) → k) :=
        LinearMap.pi (Fin.cons ℓ (fun j => (LinearMap.proj j).comp g))
      refine ⟨f, ?_⟩
      intro i x hx y hy hf
      have hlxy : ℓ x = ℓ y := by simpa [f] using congrFun hf 0
      have hgxy : g x = g y := by
        funext j
        simpa [f] using congrFun hf j.succ
      have hxy : x - y ∈ Q i := ⟨(P i).sub_mem hx hy, LinearMap.mem_ker.mpr
        (by rw [map_sub, hlxy, sub_self])⟩
      have heq : g (x - y) = g 0 := by rw [map_sub, hgxy, sub_self, map_zero]
      exact sub_eq_zero.mp (hg i hxy ((Q i).zero_mem) heq)

end MetabelianHyperfinite.Cut
