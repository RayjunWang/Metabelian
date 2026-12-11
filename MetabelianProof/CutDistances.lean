import MetabelianProof.CutChart
import MetabelianProof.CutIntegral

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord LocalHirschHyperfinite

variable {G H X I : Type*} [Group G] [Group H] [MulAction G X] [MulAction H X]
  [MeasurableSpace X] [MeasurableEq X] [Countable G] [Countable H]
  [MeasurableConstSMul G X] [MeasurableConstSMul H X]

theorem localCoord_close {B : Finset H} {hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B}
    {N r E : ℕ} {Z : Set X} {φ : X → H →* Multiplicative (I → ℤ)}
    {z x y : X} (hzZ : z ∈ Z) (hz : GoodChart B N (φ z) z)
    (hr : r ≤ 2 * N)
    (hBound : ∀ u, IsWord B r u → ∀ i, |(φ z u).toAdd i| ≤ (E : ℤ))
    (hx : x ∈ (wordNear (X := X) B hInv).ball z (4 * N))
    (hy : y ∈ (wordNear (X := X) B hInv).ball z (4 * N))
    (hxy : (wordNear (X := X) B hInv).near r x y) :
    Close E (localCoord B N Z φ z x) (localCoord B N Z φ z y) := by
  obtain ⟨g, hg, he⟩ := wordNear_near_iff.mp hxy
  apply close_symm
  intro i
  have h := localCoord_move hInv hzZ hz ((wordNear_near_iff (hInv := hInv)).mp hx)
    ((wordNear_near_iff (hInv := hInv)).mp hy) (word_mono (fun _ h => h) hr hg) he
  have heq := congrFun h i
  change localCoord B N Z φ z y i - localCoord B N Z φ z x i = (φ z g).toAdd i at heq
  rw [heq]
  exact hBound g hg i

theorem localCoord_conjugate_move {B : Finset G} {C : Finset H}
    {hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B} {hC : ∀ ⦃g⦄, g ∈ C → g⁻¹ ∈ C}
    {N r : ℕ} {Z : Set X} {φ : X → H →* Multiplicative (I → ℤ)}
    {act : X → X} {e : G →* H}
    (hWords : ∀ g ∈ B, e g ∈ C) (hAction : ∀ (g : G) (x : X), e g • act x = act (g • x))
    {z x y : X} (hzZ : z ∈ Z) (hz : GoodChart C N (φ z) z)
    (hr : r ≤ 2 * N)
    (hx : act x ∈ (wordNear (X := X) C hC).ball z (4 * N))
    (hy : act y ∈ (wordNear (X := X) C hC).ball z (4 * N))
    (hxy : (wordNear (X := X) B hB).near r x y) :
    ∃ g : G, IsWord B r g ∧ g • x = y ∧
      localCoord C N Z φ z (act y) - localCoord C N Z φ z (act x) = (φ z (e g)).toAdd := by
  obtain ⟨g, hg, rfl⟩ := wordNear_near_iff.mp hxy
  have hw := word_map e hWords (word_mono (fun _ h => h) hr hg)
  exact ⟨g, hg, rfl, localCoord_move hC hzZ hz ((wordNear_near_iff (hInv := hC)).mp hx)
    ((wordNear_near_iff (hInv := hC)).mp hy) hw (hAction g x)⟩

theorem localCoord_comp {B : Finset G} {C : Finset H}
    {hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B} {hC : ∀ ⦃g⦄, g ∈ C → g⁻¹ ∈ C}
    {N r : ℕ} {Z : Set X} {φ : X → H →* Multiplicative (I → ℤ)} {e : G →* H}
    (hWord : ∀ g ∈ B, e g ∈ C) (hAction : ∀ (g : G) (x : X), e g • x = g • x)
    {z x y : X} (hzZ : z ∈ Z) (hz : GoodChart C N (φ z) z) (hr : r ≤ 2 * N)
    (hPath : (wordNear (X := X) B hB).comp r
      ((wordNear (X := X) C hC).ball z (4 * N)) x y) :
    ∃ g : G, g • x = y ∧ localCoord C N Z φ z y - localCoord C N Z φ z x =
      (φ z (e g)).toAdd := by
  rcases hPath with ⟨_, h⟩
  induction h with
  | refl => exact ⟨1, one_smul G x, by rw [map_one, map_one]; exact sub_self _⟩
  | @tail v w _ hvw ih =>
    obtain ⟨g, hg, hφg⟩ := ih
    obtain ⟨d, _, hd, hφd⟩ := localCoord_conjugate_move (act := id) hWord hAction
      hzZ hz hr hvw.1 hvw.2.1 hvw.2.2
    simp only [id_eq] at hφd
    refine ⟨d * g, by rw [mul_smul, hg, hd], ?_⟩
    rw [map_mul, map_mul]
    change localCoord C N Z φ z w - localCoord C N Z φ z x =
      (φ z (e d)).toAdd + (φ z (e g)).toAdd
    rw [← hφd, ← hφg]
    abel

section Inverse

variable {A : Type*} [CommGroup A] [Group.FG A] [MulAction A X] [Countable A]
  [MeasurableConstSMul A X]

theorem exists_inverse_word_bound [Finite I] {B : Finset A}
    (hB : ∀ ⦃u⦄, u ∈ B → u⁻¹ ∈ B)
    (hGen : Subgroup.closure (B : Set A) = ⊤)
    (ψ : A →* Multiplicative (I → ℤ)) (K : Subgroup A)
    (hKill : ∀ g ∈ K, ψ g = 1)
    (hTorsion : ∀ g, ψ g = 1 → ∃ n : ℕ, 0 < n ∧ g ^ n ∈ K)
    (M : ℕ) :
    ∃ C : ℕ, ∀ (x : X), K ≤ MulAction.stabilizer A x → ∀ g : A,
      (∀ i, |(ψ g).toAdd i| ≤ (M : ℤ)) →
      (wordNear (X := X) B hB).near C x (g • x) := by
  classical
  let ψ' : Additive A →+ (I → ℤ) := {
    toFun := fun a => (ψ a.toMul).toAdd
    map_zero' := by change (ψ 1).toAdd = 0; rw [map_one]; rfl
    map_add' := fun a b => by change (ψ (a.toMul * b.toMul)).toAdd = _; rw [map_mul]; rfl }
  have hKill' : ∀ g ∈ K.toAddSubgroup, ψ' g = 0 := by
    intro g hg
    change (ψ g.toMul).toAdd = 0
    rw [hKill g.toMul hg]
    rfl
  have hTorsion' : ∀ g, ψ' g = 0 → ∃ n : ℕ, 0 < n ∧ n • g ∈ K.toAddSubgroup := by
    intro g hg
    have he : ψ g.toMul = 1 := congrArg Multiplicative.ofAdd hg
    exact hTorsion _ he
  obtain ⟨V, hV⟩ := exists_coordinate_box_representatives ψ' K.toAddSubgroup hKill' hTorsion' M
  have hex (g : Additive A) : ∃ r, IsWord B r g.toMul :=
    (exists_isWord_iff_mem_closure hB _).mpr (hGen ▸ Subgroup.mem_top _)
  let C := V.sup (fun g => (hex g).choose)
  refine ⟨C, fun x hx g hg => ?_⟩
  obtain ⟨u, hu, hdiff⟩ := hV (Additive.ofMul g) hg
  have hle : (hex u).choose ≤ C := Finset.le_sup (f := fun g => (hex g).choose) hu
  have hw : IsWord B C u.toMul :=
    word_mono (fun _ h => h) hle (hex u).choose_spec
  change g / u.toMul ∈ K at hdiff
  rw [div_eq_mul_inv] at hdiff
  have hfix : (g * u.toMul⁻¹) • x = x := hx hdiff
  have he : u.toMul • x = g • x := by
    have hh := congrArg (u.toMul • ·) hfix
    rw [← mul_smul, mul_left_comm, mul_inv_cancel, mul_one] at hh
    exact hh.symm
  exact wordNear_near_iff.mpr ⟨u.toMul, hw, he⟩

end Inverse

end MetabelianHyperfinite.Cut
