import MetabelianProof.CoreStages
import MetabelianProof.CoreRelations

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace MetabelianHyperfinite

open Set

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)] [MulAction G X]

/-- Inside a bounded stabilizer piece, products of two test labels whose
projection fixes the point admit a common finite horizontal alphabet. -/
theorem QuotientStages.exists_finite_repair (Q : QuotientStages G A)
    (L : ProperIntegerLength G) (m : ℕ) (P : {K : Subgroup (G ⧸ A) // K ≤ Q.stage m})
    (S : Finset G) (Y : Set X) (b : ℕ)
    (hP : ∀ y ∈ Y, Q.projectedStabilizer m y = P)
    (hB : ∀ y ∈ Y, Q.stabilizerHeight L m y ≤ b) :
    ∃ R : Finset G, (R : Set G) ⊆ A ∧
      ∀ s ∈ S, ∀ t ∈ S, QuotientGroup.mk' A (s * t) ∈ P.val →
        ∀ y ∈ Y, moveRel (R : Set G) y ((s * t) • y) := by
  classical
  let B := (L.finite_ball b).toFinset
  let π := QuotientGroup.mk' A
  let I := ↥(S : Set G) × ↥(S : Set G) × ↥(B.powerset : Set (Finset G))
  let d (i : I) : G := i.1.val * i.2.1.val
  let H (i : I) : Subgroup G := Subgroup.closure (i.2.2.val : Set G)
  let w (i : I) : G := if h : π (d i) ∈ (H i).map π then Classical.choose h else 1
  let r (i : I) : G := d i * (w i)⁻¹
  let R₀ : Set G := Set.range r ∩ A
  have hR₀ : R₀.Finite := (finite_range r).inter_of_left _
  let R := hR₀.toFinset
  refine ⟨R, fun g hg => ((hR₀.mem_toFinset.mp hg : g ∈ R₀)).2, ?_⟩
  intro s hs t ht hst y hy
  obtain ⟨u, hu, hU⟩ := Q.witness_at_stabilizerHeight L m y
  rw [hP y hy] at hu
  let T := u.toFinset
  have hT₀ : T ∈ B.powerset := by
    apply Finset.mem_powerset.mpr
    intro g hg
    exact (L.finite_ball b).mem_toFinset.mpr
      ((hU g (List.mem_toFinset.mp hg)).2.2.trans (hB y hy))
  let i : I := ⟨⟨s, hs⟩, ⟨t, ht⟩, ⟨T, hT₀⟩⟩
  have hImg : π '' (T : Set G) = {q | q ∈ Q.generators m P} := by
    ext q
    rw [← hu]
    simp only [mem_image, Finset.mem_coe, mem_ofPred_eq, List.mem_map]
    exact ⟨fun ⟨g, hg, he⟩ => ⟨g, List.mem_toFinset.mp hg, he⟩,
      fun ⟨g, hg, he⟩ => ⟨g, List.mem_toFinset.mpr hg, he⟩⟩
  have hp : π (d i) ∈ (H i).map π := by
    change π (s * t) ∈ (Subgroup.closure (T : Set G)).map π
    rw [MonoidHom.map_closure, hImg, Q.generate]
    exact hst
  have hw : w i ∈ H i ∧ π (w i) = π (d i) := by
    have he : w i = Classical.choose hp := dif_pos hp
    rw [he]
    exact ⟨(Classical.choose_spec hp).1, (Classical.choose_spec hp).2⟩
  have hWFix : w i • y = y := by
    have hLe : H i ≤ MulAction.stabilizer G y := (Subgroup.closure_le _).mpr
      (fun g hg => MulAction.mem_stabilizer_iff.mpr (hU g (List.mem_toFinset.mp hg)).2.1)
    exact MulAction.mem_stabilizer_iff.mp (hLe hw.1)
  have hRA : r i ∈ A := by
    apply (QuotientGroup.eq_one_iff (r i)).mp
    change π (d i * (w i)⁻¹) = 1
    rw [map_mul, map_inv, hw.2, mul_inv_cancel]
  have hInvFix : (w i)⁻¹ • y = y := by
    have he := congrArg (fun z : X => (w i)⁻¹ • z) hWFix
    rwa [inv_smul_smul, eq_comm] at he
  refine ⟨r i, hR₀.mem_toFinset.mpr ⟨⟨i, rfl⟩, hRA⟩, ?_⟩
  change (d i * (w i)⁻¹) • y = d i • y
  rw [mul_smul, hInvFix]

end MetabelianHyperfinite
