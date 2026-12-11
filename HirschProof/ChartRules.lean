import HirschProof.ChartComponents
import Mathlib.Topology.Piecewise

set_option autoImplicit false

open Set Topology

namespace LocalHirschHyperfinite.ChartModel

variable {Γ : Type*} [Group Γ] [Countable Γ] (cap : Layer Γ → ℕ)

/-- The finite observations, output color, and normalizing displacement of a chart. -/
structure Rules (K : Finset Γ) (d : ℕ) where
  V : Finset Γ
  W : Finset (Addr Γ)
  color : Space cap → Fin (d+1)
  normalizer : Space cap → Γ
  normalizer_mem : ∀ z, normalizer z ∈ V
  read : ∀ x y, (∀ a ∈ W, x.val a = y.val a) →
    color x = color y ∧ normalizer x = normalizer y
  equivariant : ∀ z g, g ∈ K → color z = color (g • z) →
    normalizer (g • z) * g = normalizer z

set_option maxHeartbeats 1000000 in
theorem exists_rules (K : Finset Γ) (hK : SymmetricMoves K) (h1 : (1 : Γ) ∈ K) (d : ℕ)
    (hDAD : CompactClopenDADLE Γ d) : Nonempty (Rules cap K d) := by
  classical
  obtain ⟨U,hU,hCover,N,hN⟩ := hDAD (Space cap) (clopen_basis cap) (continuous_translate cap)
    (free cap) K hK
  let V := wordBall K N
  have hV₁ : (1 : Γ) ∈ V := one_mem_wordBall K N
  have hV (i : Fin (d+1)) (z w : Space cap) (h : TestComponent K (U i) z w) :
      ∃ t ∈ V, t • z = w := components_in_wordBall cap K hK h1 (hN i) h
  let J : Layer Γ := ⟨((V ×ˢ V).image fun p : Γ × Γ => p.2 * p.1⁻¹).erase 1, by simp⟩
  let label (z : Space cap) : Palette cap J := z.val (J,1)
  have hLabel (z : Space cap) {a b : Γ} (ha : a ∈ V) (hb : b ∈ V) (he : a ≠ b) :
      label (a • z) ≠ label (b • z) := by
    have hba : b*a⁻¹ ≠ 1 := by
      intro h
      have hg := congrArg (fun t : Γ => t*a) h
      apply he
      simpa [mul_assoc] using hg.symm
    have hmem : b*a⁻¹ ∈ J.val := Finset.mem_erase.mpr
      ⟨hba, Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩
    have h := z.property J (b*a⁻¹) hmem a
    have hb' : b*a⁻¹*a = b := by simp [mul_assoc]
    rw [hb'] at h
    change z.val (J,1*a) ≠ z.val (J,1*b)
    rw [one_mul,one_mul]
    exact h.symm
  have hc (z : Space cap) : ∃ i : Fin (d+1), z ∈ U i ∧ ∀ j, z ∈ U j → i ≤ j := by
    let A := Finset.univ.filter (fun i : Fin (d+1) => z ∈ U i)
    have hA : A.Nonempty := by
      obtain ⟨i,hi⟩ := hCover z
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    exact ⟨A.min' hA,(Finset.mem_filter.mp (A.min'_mem hA)).2,
      fun j hj => A.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩
  choose c hcMem hcMin using hc
  have hm (z : Space cap) :
      ∃ t ∈ V, TestComponent K (U (c z)) z (t • z) ∧
        ∀ w, TestComponent K (U (c z)) z w → label (t • z) ≤ label w := by
    let A := V.filter (fun t => TestComponent K (U (c z)) z (t • z))
    have hA : A.Nonempty := by
      refine ⟨1,Finset.mem_filter.mpr ⟨hV₁,?_⟩⟩
      rw [one_smul]
      exact ⟨hcMem z,.refl⟩
    obtain ⟨t,ht,htMin⟩ := A.exists_min_image (fun t => label (t • z)) hA
    refine ⟨t,(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2,fun w hw => ?_⟩
    obtain ⟨s,hs,rfl⟩ := hV _ _ _ hw
    exact htMin s (Finset.mem_filter.mpr ⟨hs,hw⟩)
  choose m hmV hmComp hmMin using hm
  have obs (j : Fin (d+1) × ↥V) : ∃ win : Finset (Addr Γ),
      ∀ x y : Space cap, (∀ a ∈ win, x.val a = y.val a) →
        (j.2.val • x ∈ U j.1 ↔ j.2.val • y ∈ U j.1) := by
    let A := (fun z : Space cap => j.2.val • z) ⁻¹' U j.1
    have hA : IsClopen A := (hU j.1).preimage (continuous_translate cap j.2.val)
    let bit (z : Space cap) := if z ∈ A then true else false
    have hb : Continuous bit := by
      show Continuous (A.piecewise (fun _ => true) (fun _ => false))
      exact continuous_piecewise (by rw [hA.frontier_eq]; simp) continuousOn_const continuousOn_const
    obtain ⟨W,hW⟩ := finite_window cap bit hb
    refine ⟨W,fun x y h => ?_⟩
    have he := hW x y h
    change x ∈ A ↔ y ∈ A
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp_all [bit]
  choose win hwin using obs
  let W : Finset (Addr Γ) := Finset.univ.biUnion win ∪ V.image (J,·)
  have ho {x y : Space cap} (hxy : ∀ a ∈ W, x.val a = y.val a) :
      ∀ i t, t ∈ V → (t • x ∈ U i ↔ t • y ∈ U i) := by
    intro i t ht
    let j : Fin (d+1) × ↥V := (i,⟨t,ht⟩)
    exact hwin j x y fun a ha => hxy a (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ha⟩))
  have hLabels {x y : Space cap} (hxy : ∀ a ∈ W, x.val a = y.val a) :
      ∀ t ∈ V, label (t • x) = label (t • y) := by
    intro t ht
    change x.val (J,1*t) = y.val (J,1*t)
    rw [one_mul]
    exact hxy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (J,·) ht))
  refine ⟨⟨V,W,c,m,hmV,?_,?_⟩⟩
  · intro x y hxy
    have hcc : c x = c y := by
      apply le_antisymm
      · apply hcMin x
        have hh := ho hxy (c y) 1 hV₁
        simpa only [one_smul] using hh.mpr (by simpa only [one_smul] using hcMem y)
      · apply hcMin y
        have hh := ho hxy (c x) 1 hV₁
        simpa only [one_smul] using hh.mp (by simpa only [one_smul] using hcMem x)
    refine ⟨hcc,?_⟩
    have hTest (g : Γ) :
        TestComponent K (U (c x)) x (g • x) ↔ TestComponent K (U (c y)) y (g • y) := by
      rw [← hcc]
      exact components_agree cap K V hV₁ (U (c x)) (hV (c x)) (ho hxy (c x)) g
    have hle₁ := hmMin x _ ((hTest (m y)).mpr (hmComp y))
    have hle₂ := hmMin y _ ((hTest (m x)).mp (hmComp x))
    have hmx := hLabels hxy (m x) (hmV x)
    have hmy := hLabels hxy (m y) (hmV y)
    rw [← hmx,← hmy] at hle₂
    by_contra hn
    exact hLabel x (hmV x) (hmV y) hn (le_antisymm hle₁ hle₂)
  · intro z g hg heq
    have hzg : TestComponent K (U (c z)) z (g • z) :=
      ⟨hcMem z,.single ⟨hcMem z,heq.symm ▸ hcMem (g • z),g,hg,rfl⟩⟩
    have hgNorm := hmComp (g • z)
    rw [← heq] at hgNorm
    have h₁ := test_trans cap hzg hgNorm
    have h₂ := test_trans cap (test_symm cap hK hzg) (hmComp z)
    have hle₁ := hmMin z _ h₁
    have hle₂ := hmMin (g • z) _ (heq ▸ h₂)
    obtain ⟨t,ht,hEq⟩ := hV _ _ _ h₁
    have hmark : label (m z • z) = label (t • z) := by
      rw [hEq]
      exact le_antisymm hle₁ hle₂
    have hmEq : m z = t := by
      by_contra hn
      exact hLabel z (hmV z) ht hn hmark
    apply smul_injective cap z
    change (m (g • z) * g) • z = m z • z
    rw [mul_smul, hmEq, hEq]

end LocalHirschHyperfinite.ChartModel
