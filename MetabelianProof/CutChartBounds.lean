import MetabelianProof.CutDistances
import MetabelianProof.CutStabilizers

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord LocalHirschHyperfinite

variable {D H X J : Type*} [CommGroup D] [CommGroup H] [Group.FG D] [Group.FG H]
  [Countable D] [Countable H] [MulAction D X] [MulAction H X] [MeasurableSpace X]
  [MeasurableEq X] [MeasurableConstSMul D X] [MeasurableConstSMul H X] [Fintype J]

theorem exists_multiplicative_coordinates (e : J → D →* H) (K : Subgroup H) :
    ∃ φ : H →* Multiplicative (Fin (abelianRank D) → ℤ),
      (∀ h ∈ K, φ h = 1) ∧ ∀ j g, φ (e j g) = 1 →
        ∃ n : ℕ, 0 < n ∧ (e j g) ^ n ∈ K := by
  let e' (j : J) : Additive D →+ Additive H := {
    toFun := fun g => Additive.ofMul (e j g.toMul)
    map_zero' := by change Additive.ofMul (e j 1) = 0; rw [map_one]; rfl
    map_add' := fun a b => by
      change Additive.ofMul (e j (a.toMul * b.toMul)) = _
      rw [map_mul]
      rfl }
  have hRank (j : J) : Module.finrank ℚ (Rationalized (Additive D)) ≤ abelianRank D :=
    le_of_eq (finrank_rationalized_eq_abelianRank D)
  obtain ⟨φ', hk, ht⟩ := exists_integral_coordinates (fun _ : J => Additive D) e'
    K.toAddSubgroup (abelianRank D) hRank
  let φ : H →* Multiplicative (Fin (abelianRank D) → ℤ) := {
    toFun := fun h => Multiplicative.ofAdd (φ' (Additive.ofMul h))
    map_one' := by change Multiplicative.ofAdd (φ' 0) = 1; rw [map_zero]; rfl
    map_mul' := fun x y => by
      change Multiplicative.ofAdd (φ' (Additive.ofMul x + Additive.ofMul y)) = _
      rw [map_add]; rfl }
  refine ⟨φ, ?_, ?_⟩
  · intro g hg
    change Multiplicative.ofAdd (φ' (Additive.ofMul g)) = 1
    have hzero := hk (Additive.ofMul g) hg
    rw [hzero]
    rfl
  · intro j g hg
    have hz := congrArg Multiplicative.toAdd hg
    exact ht j (Additive.ofMul g) hz

/-- All coordinate estimates for one stabilizer threshold can be chosen
before fixing the chart radius. -/
theorem exists_uniform_chart_bounds
    (B : Finset D) (hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B)
    (hGen : Subgroup.closure (B : Set D) = ⊤)
    (C : Finset H) (T : ℕ) (e : J → D →* H) :
    ∃ φ : X → H →* Multiplicative (Fin (abelianRank D) → ℤ), ∃ F M : ℕ → ℕ,
      (∀ u, Measurable fun z => (φ z u).toAdd) ∧
      (∀ z u r, IsWord C r u → ∀ i, |(φ z u).toAdd i| ≤ (F r : ℤ)) ∧
      (∀ z N, WithinIsolator C T (10 * N) z → GoodChart C N (φ z) z) ∧
      ∀ z j (m : ℕ) x, (visibleStabilizer C T z).comap (e j) ≤ MulAction.stabilizer D x →
        ∀ g : D, (∀ i, |(φ z (e j g)).toAdd i| ≤ (m : ℤ)) →
          (wordNear (X := X) B hB).near (M m) x (g • x) := by
  classical
  let W := (ball C T).powerset
  let K (U : Finset H) := Subgroup.closure (U : Set H)
  choose φ hKill hTorsion using fun U : Finset H => exists_multiplicative_coordinates e (K U)
  let ψ (z : X) := φ (fixingWords C T z)
  have hW (z : X) : fixingWords C T z ∈ W :=
    Finset.mem_powerset.mpr (fixingWords_subset_ball C T z)
  let P (r : ℕ) := (W ×ˢ ball C r) ×ˢ (Finset.univ : Finset (Fin (abelianRank D)))
  let f (Ui : (Finset H × H) × Fin (abelianRank D)) :=
    ((φ Ui.1.1 Ui.1.2).toAdd Ui.2).natAbs
  let F (r : ℕ) := (P r).sup f
  have hBound (U : Finset H) (j : J) (m : ℕ) :
      ∃ b : ℕ, ∀ (x : X), (K U).comap (e j) ≤ MulAction.stabilizer D x →
        ∀ g, (∀ i, |(φ U (e j g)).toAdd i| ≤ (m : ℤ)) →
          (wordNear (X := X) B hB).near b x (g • x) := by
    apply exists_inverse_word_bound hB hGen ((φ U).comp (e j)) ((K U).comap (e j))
    · exact fun g hg => hKill U _ hg
    · intro g hg
      obtain ⟨n, hn, hgn⟩ := hTorsion U j g hg
      refine ⟨n, hn, ?_⟩
      change e j (g ^ n) ∈ K U
      rwa [map_pow]
  choose bounds hbounds using hBound
  let M (m : ℕ) := (W ×ˢ (Finset.univ : Finset J)).sup (fun Uj => bounds Uj.1 Uj.2 m)
  refine ⟨ψ, F, M, ?_, ?_, ?_, ?_⟩
  · intro u V hV
    have he : (fun z => (ψ z u).toAdd) ⁻¹' V = ⋃ U : Finset H,
        {z : X | fixingWords C T z = U ∧ (φ U u).toAdd ∈ V} := by
      ext z
      simp [ψ]
    rw [he]
    exact MeasurableSet.iUnion fun U => (measurableSet_fixingWords_eq C T U).inter
      (MeasurableSet.const _)
  · intro z u r hu i
    have hMem : ((fixingWords C T z, u), i) ∈ P r :=
      Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hW z, (mem_ball _ _ _).mpr hu⟩, Finset.mem_univ _⟩
    have hle := Finset.le_sup (f := f) hMem
    change ((ψ z u).toAdd i).natAbs ≤ F r at hle
    rw [← Int.natCast_natAbs]
    exact_mod_cast hle
  · intro z N hN u hu he
    obtain ⟨n, hn, huK⟩ := mem_stabilizerSpan_iff.mp (hN u (mem_fixingWords.mpr ⟨hu, he⟩))
    have hPow := hKill (fixingWords C T z) (u ^ n) huK
    rw [map_pow] at hPow
    change ψ z u = 1
    apply Multiplicative.toAdd.injective
    funext i
    have hZero := congrFun (congrArg Multiplicative.toAdd hPow) i
    change n • ((ψ z u).toAdd i) = 0 at hZero
    rw [nsmul_eq_mul] at hZero
    exact (mul_eq_zero.mp hZero).resolve_left (by exact_mod_cast hn.ne')
  · intro z j m x hStab g hg
    have hMem : (fixingWords C T z, j) ∈ W ×ˢ (Finset.univ : Finset J) :=
      Finset.mem_product.mpr ⟨hW z, Finset.mem_univ j⟩
    have hUp : bounds (fixingWords C T z) j m ≤ M m :=
      Finset.le_sup (f := fun Uj => bounds Uj.1 Uj.2 m) hMem
    exact (wordNear (X := X) B hB).mono hUp (hbounds _ _ _ _ hStab _ hg)

end MetabelianHyperfinite.Cut
