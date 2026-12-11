import MetabelianProof.CoverComparison
import MetabelianProof.Palette
import MetabelianProof.PaletteCharts

set_option autoImplicit false
noncomputable section

open scoped Pointwise
open Set

namespace LocalHirschHyperfinite.ChartModel

open MetabelianHyperfinite

variable {Γ : Type*} [Group Γ] [Countable Γ] {K : Finset Γ} {d : ℕ}

private def Rules.basicMoves (r : Rules (fun _ : Layer Γ => 0) K d) : Finset Γ := by
  classical
  exact K ∪ r.V ∪ r.W.image Prod.snd ∪ r.activeLayers.biUnion symmetrizeLayer

/-- A common finite word alphabet containing all observed layers, all sites
of the chart rule, and the test moves. -/
def Rules.chartMoves (r : Rules (fun _ : Layer Γ => 0) K d) : Finset Γ := by
  classical
  exact insert 1 (r.basicMoves ∪ r.basicMoves⁻¹)

theorem Rules.one_mem_chartMoves (r : Rules (fun _ : Layer Γ => 0) K d) :
    1 ∈ r.chartMoves := by
  classical
  exact Finset.mem_insert_self _ _

theorem Rules.chartMoves_inv (r : Rules (fun _ : Layer Γ => 0) K d) :
    ∀ ⦃t⦄, t ∈ r.chartMoves → t⁻¹ ∈ r.chartMoves := by
  classical
  intro t ht
  simp only [Rules.chartMoves, Finset.mem_insert, Finset.mem_union, Finset.mem_inv] at ht ⊢
  rcases ht with rfl | h | ⟨u,hu,hut⟩
  · exact Or.inl inv_one
  · exact Or.inr (Or.inr ⟨t,h,rfl⟩)
  · exact Or.inr (Or.inl (by rw [← hut,inv_inv]; exact hu))

private theorem Rules.basicMoves_subset (r : Rules (fun _ : Layer Γ => 0) K d) :
    r.basicMoves ⊆ r.chartMoves := by
  classical
  intro v hv
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)

theorem Rules.K_subset_chartMoves (r : Rules (fun _ : Layer Γ => 0) K d) :
    K ⊆ r.chartMoves := by
  classical
  intro v hv
  exact r.basicMoves_subset (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))

theorem Rules.V_subset_chartMoves (r : Rules (fun _ : Layer Γ => 0) K d) :
    r.V ⊆ r.chartMoves := by
  classical
  intro v hv
  exact r.basicMoves_subset (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv)))

theorem Rules.W_subset_chartMoves (r : Rules (fun _ : Layer Γ => 0) K d) :
    ∀ a ∈ r.W, a.2 ∈ r.chartMoves := by
  classical
  intro a ha
  exact r.basicMoves_subset (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ ha)))

theorem Rules.layer_subset_chartMoves (r : Rules (fun _ : Layer Γ => 0) K d) :
    ∀ j ∈ r.activeLayers, symmetrizeLayer j ⊆ r.chartMoves := by
  classical
  intro j hj v hv
  exact r.basicMoves_subset (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,hv⟩))

variable {G X : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
variable {A : Subgroup G} [A.Normal]

/-- The geometric chart radius and seed alphabet are fixed before the
horizontal word-length budget for coloring it. -/
structure HorizontalPlan (r : Rules (fun _ : Layer Γ => 0) K d)
    (A : Subgroup G) (L : ProperIntegerLength G) (σ : Γ → G) (slope : ℕ)
    (X : Type*) [MulAction G X] [MeasurableSpace X] where
  R : ℕ
  Rlarge : 2 ≤ R
  p : ℕ
  p_pos : 1 ≤ p
  p_layer : ∀ j ∈ r.activeLayers, (symmetrizeLayer j).card+1 ≤ p
  ruleSites : r.V ⊆ PaletteWord.ball r.chartMoves R
  readSites : ∀ j, r.readSites (fun _ => p) K j ⊆ PaletteWord.ball r.chartMoves R
  seed : ∀ M : ℕ, ∃ c : X → Fin p, Measurable c ∧
    ∀ x : X, ∀ u ∈ r.chartMoves, ¬ moveRel (A : Set G) x (σ u • x) →
      ∀ a ∈ horizontalWordBall A L (slope*(R+1)) M,
      ∀ b ∈ horizontalWordBall A L (slope*(R+1)) M,
        c x ≠ c (b • (σ u • (a • x)))

theorem HorizontalPlan.R_ge_one {r : Rules (fun _ : Layer Γ => 0) K d}
    {L : ProperIntegerLength G} {σ : Γ → G} {slope : ℕ}
    (P : HorizontalPlan r A L σ slope X) : 1 ≤ P.R :=
  (by decide : 1 ≤ 2).trans P.Rlarge

private theorem tripleExp_mono : Monotone PaletteScale.tripleExp := by
  intro a b hab
  unfold PaletteScale.tripleExp
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) hab))

private theorem le_tripleExp (a : ℕ) : a ≤ PaletteScale.tripleExp a := by
  unfold PaletteScale.tripleExp
  exact (Nat.lt_two_pow_self (n := a)).le.trans ((Nat.lt_two_pow_self (n := 2^a)).le.trans
    (Nat.lt_two_pow_self (n := 2^(2^a))).le)

attribute [local instance] Classical.propDecidable in
theorem Rules.exists_horizontalPlan [StandardBorelSpace X] [MeasurableConstSMul G X]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] [IsMulCommutative (G ⧸ A)]
    (r : Rules (fun _ : Layer Γ => 0) K d) (L : ProperIntegerLength G)
    (σ : Γ → G) (slope : ℕ) : Nonempty (HorizontalPlan r A L σ slope X) := by
  classical
  let M := r.chartMoves.image σ
  let S := insert 1 (M ∪ M⁻¹)
  have hS : ∀ g ∈ S, g⁻¹ ∈ S := by
    intro g hg
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_inv] at hg ⊢
    rcases hg with rfl | h | ⟨u,hu,hug⟩
    · exact Or.inl inv_one
    · exact Or.inr (Or.inr ⟨g,h,rfl⟩)
    · exact Or.inr (Or.inl (by rw [← hug,inv_inv]; exact hu))
  obtain ⟨B,hB,hcolors⟩ := horizontalPaletteExplicit (X := X) A L S hS
  let b := B*(slope+1) + r.chartMoves.card+1
  let p (R : ℕ) := PaletteScale.tripleExp (b*(R+1))
  obtain ⟨R,hR,hRV,hRD⟩ := r.exists_readSites_radius r.chartMoves K
    r.K_subset_chartMoves r.V_subset_chartMoves r.W_subset_chartMoves r.layer_subset_chartMoves
    (fun R _ => p R) b (fun _ _ _ => le_rfl)
  have hbig : b ≤ p R :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (le_tripleExp _)
  refine ⟨⟨R,hR,p R,by dsimp [b] at hbig; omega,?_,hRV,hRD,?_⟩⟩
  · intro j hj
    have hcard := Finset.card_le_card (r.layer_subset_chartMoves j hj)
    dsimp [b] at hbig
    omega
  · intro m
    obtain ⟨c,hm,hc⟩ := hcolors (slope*(R+1)) m
    have hle : B*(slope*(R+1)+1) ≤ b*(R+1) := by
      have h₁ : slope*(R+1)+1 ≤ (slope+1)*(R+1) := by
        rw [Nat.add_mul,one_mul]
        omega
      have h₂ : B*(slope+1) ≤ b := by dsimp [b]; omega
      calc
        _ ≤ B*((slope+1)*(R+1)) := Nat.mul_le_mul_left _ h₁
        _ = (B*(slope+1))*(R+1) := (Nat.mul_assoc _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ h₂
    let inc := Fin.castLE (tripleExp_mono hle)
    refine ⟨inc ∘ c,(measurable_of_countable inc).comp hm,?_⟩
    intro x u hu ih a ha b hb hEq
    have hu' : σ u ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem σ hu))
    apply hc x (σ u) hu' ih a ha b hb
    apply Fin.ext
    exact congrArg (fun y : Fin (p R) => y.val) hEq

end LocalHirschHyperfinite.ChartModel
