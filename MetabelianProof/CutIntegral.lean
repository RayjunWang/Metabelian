import MetabelianProof.CutRational
import Definitions.Def_MetabelianCells
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set TensorProduct

theorem finrank_rationalized_eq_abelianRank (A : Type*) [CommGroup A] :
    Module.finrank ℚ (Rationalized (Additive A)) = MetabelianHyperfinite.abelianRank A :=
  ((Abelianization.equivOfComm (H := A)).toAdditive.toIntLinearEquiv.baseChange
    ℤ ℚ (Additive A) (Additive (Abelianization A))).finrank_eq

/-- Choose one integer coordinate system which kills the specified subgroup,
and whose only remaining kernels on the distinguished subgroups are torsion
modulo that subgroup. -/
theorem exists_integral_coordinates {A I : Type*} [AddCommGroup A] [AddGroup.FG A] [Finite I]
    (D : I → Type*) [∀ i, AddCommGroup (D i)] [∀ i, AddGroup.FG (D i)]
    (e : (i : I) → D i →+ A) (K : AddSubgroup A) (d : ℕ)
    (hRank : ∀ i, Module.finrank ℚ (Rationalized (D i)) ≤ d) :
    ∃ Φ : A →+ (Fin d → ℤ), (∀ a ∈ K, Φ a = 0) ∧
      ∀ i v, Φ (e i v) = 0 → ∃ n : ℕ, 0 < n ∧ n • e i v ∈ K := by
  classical
  let Q := K.toIntSubmodule
  let V := Rationalized (A ⧸ Q)
  haveI : AddGroup.FG (A ⧸ Q) :=
    AddGroup.fg_of_surjective (f := Q.mkQ.toAddMonoidHom) Q.mkQ_surjective
  haveI : Module.Finite ℚ V := finite_rationalized (A ⧸ Q)
  let g (i : I) : Rationalized (D i) →ₗ[ℚ] V :=
    (Q.mkQ.comp (e i).toIntLinearMap).baseChange ℚ
  obtain ⟨f, hf⟩ := exists_common_coordinates (fun i => LinearMap.range (g i)) d
    (fun i => by
      haveI : Module.Finite ℚ (Rationalized (D i)) := finite_rationalized (D i)
      exact (g i).finrank_range_le.trans (hRank i))
  let φ := f.toAddMonoidHom.comp ((rationalize (A ⧸ Q)).comp Q.mkQ.toAddMonoidHom)
  obtain ⟨m, hm, Φ, hΦ⟩ := exists_integral_scaling φ
  refine ⟨Φ, ?_, ?_⟩
  · intro a ha
    have ha' : Q.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr ha
    funext j
    apply Int.cast_injective (α := ℚ)
    rw [hΦ]
    change (m : ℚ) * f (rationalize (A ⧸ Q) (Q.mkQ a)) j = 0
    simp [ha']
  · intro i v hv
    let q := rationalize (A ⧸ Q) (Q.mkQ (e i v))
    have hq : q ∈ LinearMap.range (g i) := by
      refine ⟨rationalize (D i) v, ?_⟩
      exact baseChange_rationalize (Q.mkQ.comp (e i).toIntLinearMap) v
    have hφ : f q = f 0 := by
      rw [map_zero]
      funext j
      have h := hΦ (e i v) j
      rw [hv] at h
      change (0 : ℚ) = (m : ℚ) * f q j at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hm.ne')
    have hzero : q = 0 := hf i hq (Submodule.zero_mem _) hφ
    obtain ⟨n, hn, hz⟩ := (rationalize_eq_zero_iff _).mp hzero
    refine ⟨n, hn, (Submodule.Quotient.mk_eq_zero Q).mp ?_⟩
    rw [← Q.mkQ_apply, map_nsmul]
    exact hz

private theorem finite_fiber_of_finite_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B) [Finite f.ker] (b : B) :
    {x | f x = b}.Finite := by
  rcases ({x | f x = b} : Set A).eq_empty_or_nonempty with hE | ⟨x, hx⟩
  · rw [hE]
    exact Set.finite_empty
  · refine (Set.finite_range (fun y : f.ker => x + (y : A))).subset ?_
    intro z hz
    have hK : z - x ∈ f.ker := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, hz, hx, sub_self]
    refine ⟨⟨z - x, hK⟩, ?_⟩
    change x + (z - x) = z
    abel

/-- When an integer coordinate map has torsion kernel modulo `H`, only
finitely many cosets modulo `H` meet each bounded coordinate box. -/
theorem exists_coordinate_box_representatives {A I : Type*} [AddCommGroup A]
    [AddGroup.FG A] [Finite I] (f : A →+ (I → ℤ)) (H : AddSubgroup A)
    (hKill : ∀ a ∈ H, f a = 0)
    (hTorsion : ∀ a, f a = 0 → ∃ n : ℕ, 0 < n ∧ n • a ∈ H)
    (M : ℕ) :
    ∃ V : Finset A, ∀ x, (∀ i, |f x i| ≤ (M : ℤ)) →
      ∃ y ∈ V, x - y ∈ H := by
  classical
  let Q := H.toIntSubmodule
  let g := Q.liftQ f.toIntLinearMap
    (fun _ h => LinearMap.mem_ker.mpr (hKill _ h))
  haveI : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  haveI : Module.Finite ℤ (A ⧸ Q) := Module.Finite.of_surjective Q.mkQ Q.mkQ_surjective
  haveI : Module.Finite ℤ g.ker := inferInstance
  haveI : Finite g.ker := Module.finite_of_fg_torsion g.ker (by
    intro s
    obtain ⟨x, hx⟩ := Q.mkQ_surjective s.val
    have hfx : f x = 0 := by
      have h := LinearMap.mem_ker.mp s.property
      rw [← hx] at h
      exact h
    obtain ⟨n, hn, hxn⟩ := hTorsion x hfx
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn'⟩, ?_⟩
    apply Subtype.ext
    have hzero : Q.mkQ (n • x) = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr hxn
    rw [map_nsmul, hx] at hzero
    simpa [natCast_zsmul] using hzero)
  let B : Set (I → ℤ) := {v | ∀ i, v i ∈ Set.Icc (-(M : ℤ)) (M : ℤ)}
  have hB : B.Finite := Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  let S : Set (A ⧸ Q) := ⋃ b ∈ B, {x | g x = b}
  have hS : S.Finite := hB.biUnion (fun b _ => finite_fiber_of_finite_ker g b)
  choose c hc using Q.mkQ_surjective
  refine ⟨hS.toFinset.image c, ?_⟩
  intro x hx
  have hfB : g (Q.mkQ x) ∈ B := fun i => abs_le.mp (hx i)
  have hs : Q.mkQ x ∈ S :=
    Set.mem_iUnion.mpr ⟨g (Q.mkQ x), Set.mem_iUnion.mpr ⟨hfB, rfl⟩⟩
  refine ⟨c (Q.mkQ x), Finset.mem_image_of_mem c (hS.mem_toFinset.mpr hs), ?_⟩
  apply (Submodule.Quotient.mk_eq_zero Q).mp
  rw [← Q.mkQ_apply, map_sub, hc, sub_self]

end MetabelianHyperfinite.Cut
