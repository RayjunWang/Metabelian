import MetabelianProof.CutProcessAll
import MetabelianProof.Palette
import MetabelianProof.CoreLength

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set Cut PaletteWord PaletteScale LocalHirschHyperfinite
open scoped Pointwise IsMulCommutative

private def symmetrize {G : Type*} [Group G] [DecidableEq G] (U : Finset G) :=
  U ∪ U⁻¹

private theorem subset_symmetrize {G : Type*} [Group G] [DecidableEq G] (U : Finset G) :
    U ⊆ symmetrize U := Finset.subset_union_left

private theorem symmetrize_inv {G : Type*} [Group G] [DecidableEq G] {U : Finset G}
    {g : G} (hg : g ∈ symmetrize U) : g⁻¹ ∈ symmetrize U := by
  rcases Finset.mem_union.mp hg with hg | hg
  · exact Finset.mem_union_right _ (Finset.inv_mem_inv hg)
  · exact Finset.mem_union_left _ (Finset.mem_inv'.mp hg)

private theorem isMulCommutative_subgroup_le {G : Type*} [Group G]
    {A D : Subgroup G} [IsMulCommutative A] (h : D ≤ A) : IsMulCommutative D :=
  IsMulCommutative.of_comm (fun u v => Subtype.ext
    (congrArg (fun a : A => a.val) (mul_comm' (Subgroup.inclusion h u) (Subgroup.inclusion h v))))

/-- Lemma 4.1. Boundaries in a finitely generated abelian subgroup cut the
remaining move components into uniformly finite sets. The families remain
separated for the prescribed moves in the ambient group. -/
theorem cutAbelianPaths
    (G X : Type*) [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul G X]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] [IsMulCommutative (G ⧸ A)]
    (Qm P : Subgroup (G ⧸ A)) (hQm : Qm.FG) (hP : P ≤ Qm)
    (D : Subgroup G) (hD : D.FG) (hDA : D ≤ A)
    (J S : Finset G)
    (hJ₁ : 1 ∈ J) (hJinv : ∀ g ∈ J, g⁻¹ ∈ J) (hJD : ∀ g ∈ J, g ∈ D)
    (hS₁ : 1 ∈ S) (hSinv : ∀ g ∈ S, g⁻¹ ∈ S)
    (hSQ : ∀ g ∈ S, QuotientGroup.mk' A g ∈ Qm)
    (Y : Set X) (hY : MeasurableSet Y)
    (hStratum : ∀ x ∈ Y,
      Qm ⊓ (MulAction.stabilizer G x).map (QuotientGroup.mk' A) = P)
    (L₀ : Finset G) (hL₀ : ∀ g ∈ L₀, g ∈ A)
    (hRepair : ∀ s ∈ S, ∀ t ∈ S, QuotientGroup.mk' A (s * t) ∈ P →
      ∀ y ∈ Y, moveRel (L₀ : Set G) y ((s * t) • y)) :
    ∃ (F : Fin (2 ^ abelianRank D) → CellFamily G X) (L : Finset G) (N : ℕ),
      (∀ g ∈ L, g ∈ A) ∧
      (∀ i, (F i).support ⊆ Y ∧ (F i).Separated (moveRel (S : Set G)) ∧
        ∀ x y, (F i).rel x y → moveRel (L : Set G) x y) ∧
      let R := Y \ (⋃ i, (F i).support)
      ∀ x ∈ R,
        let C := {y : X | y ∈ R ∧ Relation.ReflTransGen
          (fun z w : X => z ∈ R ∧ w ∈ R ∧ moveRel (J : Set G) z w) x y}
        C.Finite ∧ C.ncard ≤ N := by
  classical
  letI : IsMulCommutative D := isMulCommutative_subgroup_le hDA
  letI : Group.FG D := (Group.fg_iff_subgroup_fg D).mpr hD
  obtain ⟨Bd₀, hBd₀⟩ := Group.fg_def.mp (inferInstance : Group.FG D)
  let JD := J.attach.image (fun g : J => (⟨g.val, hJD g.val g.property⟩ : D))
  let Bd := symmetrize (Bd₀ ∪ JD)
  have hBd : ∀ ⦃g : D⦄, g ∈ Bd → g⁻¹ ∈ Bd := fun _ hg => symmetrize_inv hg
  have hGen : Subgroup.closure (Bd : Set D) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hBd₀]
    exact Subgroup.closure_mono (fun g hg => subset_symmetrize _ (Finset.mem_union_left _ hg))
  let W := wordNear (X := X) Bd hBd
  have hJNear (x y : X) (hxy : moveRel (J : Set G) x y) : W.near 1 x y := by
    obtain ⟨g, hg, he⟩ := hxy
    let d : D := ⟨g, hJD _ hg⟩
    have hm : d ∈ JD := Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_attach J _, rfl⟩
    exact (wordNear_near_iff (hInv := hBd)).mpr
      ⟨d, isWord_single (subset_symmetrize _ (Finset.mem_union_right _ hm)), he⟩
  let K := L₀ ∪ S.biUnion (fun s => Bd.image (fun d : D => s * d.val * s⁻¹))
  let H := Subgroup.closure (K : Set G)
  have hHA : H ≤ A := by
    apply (Subgroup.closure_le A).mpr
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact hL₀ _ hg
    · obtain ⟨s, _, hgs⟩ := Finset.mem_biUnion.mp hg
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hgs
      exact (inferInstance : A.Normal).conj_mem _ (hDA d.property) s
  letI : IsMulCommutative H := isMulCommutative_subgroup_le hHA
  letI : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr ⟨K, rfl⟩
  have hKh (g : G) (hg : g ∈ K) : g ∈ H := Subgroup.subset_closure hg
  let Bh := symmetrize (K.attach.image (fun g : K => (⟨g.val, hKh _ g.property⟩ : H)))
  have hBh : ∀ ⦃g : H⦄, g ∈ Bh → g⁻¹ ∈ Bh := fun _ hg => symmetrize_inv hg
  have hBhMem (g : H) (hg : g.val ∈ K) : g ∈ Bh :=
    subset_symmetrize _ (Finset.mem_image.mpr ⟨⟨g.val, hg⟩, Finset.mem_attach K _, rfl⟩)
  have heMem (s : S) (d : D) : s.val * d.val * s.val⁻¹ ∈ H := by
    have him : (MulAut.conj s.val).toMonoidHom.comp D.subtype d =
        s.val * d.val * s.val⁻¹ := rfl
    rw [← him]
    have hWord : ∃ r, IsWord Bd r d :=
      (exists_isWord_iff_mem_closure hBd _).mpr (hGen ▸ Subgroup.mem_top _)
    obtain ⟨r, hr⟩ := hWord
    exact word_mem_subgroup H (fun _ hg => hKh _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨s.val, s.property, hg⟩)))
      (word_map ((MulAut.conj s.val).toMonoidHom.comp D.subtype)
        (fun g hg => Finset.mem_image_of_mem _ hg) hr)
  let e (s : S) : D →* H :=
    ((MulAut.conj s.val).toMonoidHom.comp D.subtype).codRestrict H (heMem s)
  have hWord (s : S) (d : D) (hd : d ∈ Bd) : e s d ∈ Bh :=
    hBhMem _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨s.val, s.property, Finset.mem_image_of_mem _ hd⟩))
  let π := QuotientGroup.mk' A
  let good (s t : S) := π (t.val * s.val⁻¹) ∈ P
  have hRepair' (s t : S) (hst : good s t) (x : X) (hx : x ∈ Y) :
      ∃ b : H, IsWord Bh 1 b ∧ b • x = (t.val * s.val⁻¹) • x := by
    obtain ⟨b, hb, he⟩ := hRepair t.val t.property s.val⁻¹ (hSinv _ s.property) hst x hx
    let b' : H := ⟨b, hKh b (Finset.mem_union_left _ hb)⟩
    exact ⟨b', isWord_single (hBhMem b' (Finset.mem_union_left _ hb)), he⟩
  let L := ProperIntegerLength.ofCountable G
  let T := S * S
  have hTInv (g : G) (hg : g ∈ T) : g⁻¹ ∈ T := by
    obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_mul.mp hg
    rw [mul_inv_rev]
    exact Finset.mul_mem_mul (hSinv _ ht) (hSinv _ hs)
  obtain ⟨b, _, hp⟩ := horizontalPaletteExplicit (X := X) A L T hTInv
  let rho := Bh.sup (fun g => L.len g.val)
  have hhor {r : ℕ} {g : H} (hg : IsWord Bh r g) : g.val ∈ horizontalWordBall A L rho r := by
    apply (word_horizontal A L rho r g.val).mp
    exact word_map H.subtype (fun u hu => (mem_generators A L rho u.val).mpr
      ⟨hHA u.property, Finset.le_sup (f := fun g => L.len g.val) hu⟩) hg
  have hπ (g : G) (hg : g ∈ A) : π g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
  have hNoA (z : X) (hz : z ∈ centerDomain H Y) (s t : S) (hBad : ¬good s t) :
      ¬ moveRel (A : Set G) z ((t.val * s.val⁻¹) • z) := by
    rintro ⟨a, ha, he⟩
    obtain ⟨x, hx, h, hh, rfl⟩ := hz
    let u := h⁻¹ * (a⁻¹ * ((t.val * s.val⁻¹) * h))
    have hfix : u • x = x := by
      have he' : (t.val * s.val⁻¹) • (h • x) = a • (h • x) := he.symm
      calc
        u • x = h⁻¹ • (a⁻¹ • ((t.val * s.val⁻¹) • (h • x))) := by simp only [u, mul_smul]
        _ = x := by rw [he', inv_smul_smul, inv_smul_smul]
    have hπu : π u = π (t.val * s.val⁻¹) := by
      simp [u, hπ h (hHA hh), hπ a ha]
    apply hBad
    change π (t.val * s.val⁻¹) ∈ P
    rw [← hStratum x hx]
    exact ⟨by rw [map_mul, map_inv]; exact Qm.mul_mem (hSQ _ t.property) (Qm.inv_mem (hSQ _ s.property)),
      ⟨u, hfix, hπu⟩⟩
  have hPalette (N : ℕ) (_ : 0 < N) :
      ∃ q : X → Fin (tripleExp (b * (rho + 1))), Measurable q ∧
        ∀ z ∈ centerDomain H Y, ∀ s t : S, ¬good s t →
          ∀ u v : H, IsWord Bh (3 * N) u → IsWord Bh (3 * N) v →
            q z ≠ q (((v : G) * (t.val * s.val⁻¹) * (u : G)) • z) := by
    obtain ⟨q, hq, hGood⟩ := hp rho (3 * N)
    refine ⟨q, hq, ?_⟩
    intro z hz s t hBad u v hu hv
    have hMem : t.val * s.val⁻¹ ∈ T := Finset.mul_mem_mul t.property (hSinv _ s.property)
    simpa only [mul_smul] using hGood z _ hMem (hNoA z hz s t hBad) _ (hhor hu) _ (hhor hv)
  obtain ⟨B, C, F, hF⟩ := process_all_rounds (hBh := hBh) (hBd := hBd) (a := 1)
    hGen hS₁ hSinv hY hHA e good hWord (fun _ _ => rfl) hRepair' hPalette
  let index : (Fin (abelianRank D) → Fin 2) ≃ Fin (2 ^ abelianRank D) :=
    Fintype.equivFinOfCardEq (by simp)
  let F' (i : Fin (2 ^ abelianRank D)) := F.families (index.symm i)
  have hR : Y \ (⋃ i, (F' i).support) = F.uncovered := by
    congr 1
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨index.symm i, hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨index i, by simpa only [F', index.symm_apply_apply] using hi⟩
  obtain ⟨N, hN⟩ := W.uniformly_finite C
  refine ⟨F', F.labels, N, F.labels_mem, ?_, ?_⟩
  · intro i
    exact ⟨F.support_subset _, F.separated _, fun _ _ h => F.moves _ h⟩
  · change ∀ x ∈ Y \ (⋃ i, (F' i).support), _
    rw [hR]
    intro x hx
    let R := F.uncovered
    let U := {y : X | y ∈ R ∧ Relation.ReflTransGen
      (fun z w : X => z ∈ R ∧ w ∈ R ∧ moveRel (J : Set G) z w) x y}
    obtain ⟨Sx, hSx, hBall⟩ := hN x
    have hSub : U ⊆ (Sx : Set X) := by
      rintro y ⟨_, hy⟩
      exact hBall y (hF ⟨hx, Relation.ReflTransGen.mono
        (fun a b h => ⟨h.1, h.2.1, hJNear a b h.2.2⟩) x y hy⟩)
    exact ⟨Sx.finite_toSet.subset hSub,
      (Set.ncard_le_ncard hSub Sx.finite_toSet).trans (by simpa using hSx)⟩

end MetabelianHyperfinite
