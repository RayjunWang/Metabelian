import MetabelianProof.CutProcessRound

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord LocalHirschHyperfinite
open scoped IsMulCommutative

variable {G X : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X]
  {D H : Subgroup G} [IsMulCommutative H] [IsMulCommutative D] [Group.FG D] [Group.FG H]
  {Bd : Finset D} {Bh : Finset H}
  {hBd : ∀ ⦃g⦄, g ∈ Bd → g⁻¹ ∈ Bd} {hBh : ∀ ⦃g⦄, g ∈ Bh → g⁻¹ ∈ Bh}

theorem process_all_rounds
    {S : Finset G} {Y : Set X} {A : Set G} {a m : ℕ}
    {hBh : ∀ ⦃g⦄, g ∈ Bh → g⁻¹ ∈ Bh}
    (hGen : Subgroup.closure (Bd : Set D) = ⊤)
    (hS1 : 1 ∈ S) (hSinv : ∀ g ∈ S, g⁻¹ ∈ S)
    (hY : MeasurableSet Y) (hHA : (H : Set G) ⊆ A)
    (e : S → D →* H) (good : S → S → Prop)
    (hWord : ∀ j g, g ∈ Bd → e j g ∈ Bh)
    (hConj : ∀ (j : S) (g : D), ((e j g : H) : G) = j.val * g.val * j.val⁻¹)
    (hRepair : ∀ i j, good i j → ∀ x ∈ Y, ∃ b : H, IsWord Bh 1 b ∧
      b • x = (j.val * i.val⁻¹) • x)
    (hCrossPalette : ∀ N : ℕ, 0 < N →
      ∃ q : X → Fin m, Measurable q ∧
        ∀ z ∈ centerDomain H Y, ∀ i j, ¬good i j →
          ∀ u v : H, IsWord Bh (3 * N) u → IsWord Bh (3 * N) v →
            q z ≠ q (((v : G) * (j.val * i.val⁻¹) * (u : G)) • z)) :
    ∃ B C : ℕ, ∃ F : State (wordNear (X := X) Bd hBd) a Y S A (Fin (abelianRank D) → Fin 2) B,
      (wordNear (X := X) Bd hBd).boundComp F.uncovered a C := by
  let W := wordNear (X := X) Bd hBd
  let rank (T : ℕ) (x : X) := Module.finrank ℚ (stabilizerSpan Bh T x)
  have hSteps (k : ℕ) : ∃ T B C, ∃ F : State W a Y S A (Fin (abelianRank D) → Fin 2) B,
      F.Protects {x | rank T x < k} C := by
    induction k with
    | zero =>
      refine ⟨1, 0, 0, State.empty, ?_⟩
      intro x y hx _
      exact (Nat.not_lt_zero _ hx).elim
    | succ k ih =>
      obtain ⟨T, B, C, F, hF⟩ := ih
      obtain ⟨N, B', C', F', hT, hMore, hProtect⟩ :=
        process_round (hBh := hBh) F hGen hS1 hSinv hY hHA e good hWord hConj hRepair hCrossPalette
      refine ⟨10 * N, B', max C C', F', ?_⟩
      intro x y hx hxy
      by_cases hGood : WithinIsolator Bh T (10 * N) x
      · exact W.mono (le_max_right _ _) (hProtect ⟨(W.comp_start hxy).1, hGood⟩ hxy)
      · have hL : rank T x < rank (10 * N) x :=
          rank_strict_of_not_withinIsolator (by omega) hGood
        have hSmall : rank T x < k := by change rank (10 * N) x < k + 1 at hx; omega
        exact W.mono (le_max_left _ _) ((State.protects_mono le_rfl subset_rfl hMore hF) hSmall hxy)
  let r := Module.finrank ℚ (Rationalized (Additive H))
  obtain ⟨T, B, C, F, hF⟩ := hSteps (r + 1)
  refine ⟨B, C, F, ?_⟩
  intro x y hxy
  haveI : Module.Finite ℚ (Rationalized (Additive H)) := finite_rationalized _
  exact hF ((Submodule.finrank_le (stabilizerSpan Bh T x)).trans_lt (Nat.lt_succ_self r)) hxy

end MetabelianHyperfinite.Cut
