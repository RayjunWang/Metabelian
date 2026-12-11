import MetabelianProof.CutNear
import Mathlib.Combinatorics.SimpleGraph.Paths

set_option autoImplicit false

namespace LocalHirschHyperfinite.BorelNear

open Set

variable {X : Type*} [MeasurableSpace X] (D : BorelNear X)

/-- Enlarge a patch by the old components that meet its one-step neighborhood. -/
def absorb (a : ℕ) (old patch : Set X) : Set X :=
  patch ∪ D.saturate a old (D.thicken patch a)

theorem subset_absorb (a : ℕ) (old patch : Set X) :
    patch ⊆ D.absorb a old patch :=
  subset_union_left

theorem measurableSet_absorb {a : ℕ} {old patch : Set X}
    (ho : MeasurableSet old) (hp : MeasurableSet patch) :
    MeasurableSet (D.absorb a old patch) :=
  hp.union (D.measurableSet_saturate ho (D.measurableSet_thicken hp _) _)

theorem absorb_subset_thicken {a B : ℕ} {old patch : Set X}
    (hB : D.boundComp old a B) :
    D.absorb a old patch ⊆ D.thicken patch (B + a) := by
  rintro x (hx | ⟨y, ⟨z, hz, hyz⟩, hxy⟩)
  · exact ⟨x, hx, D.refl _ _⟩
  · exact ⟨z, hz, D.triangle (hB hxy) hyz⟩

theorem thicken_absorb_subset_thicken {a B : ℕ} {old patch : Set X}
    (hB : D.boundComp old a B) :
    D.thicken (D.absorb a old patch) a ⊆ D.thicken patch (B + 2 * a) := by
  have h := (D.thicken_mono_set (D.absorb_subset_thicken (patch := patch) hB) a).trans
    (D.thicken_thicken patch (B + a) a)
  exact h.trans (D.thicken_mono_radius patch (by omega))

/-- The exterior boundary of an enlarged patch avoids every old cell. -/
theorem disjoint_old_exterior {a : ℕ} {old patch : Set X} :
    Disjoint old (D.thicken (D.absorb a old patch) a \ D.absorb a old patch) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨⟨y, hy, hxy⟩, hxa⟩
  apply hxa
  refine Or.inr ?_
  rcases hy with hy | ⟨z, hz, hyz⟩
  · exact ⟨x, ⟨y, hy, hxy⟩, D.comp_refl hx⟩
  · exact ⟨z, hz, D.comp_trans (D.comp_single hx (D.comp_start hyz) hxy) hyz⟩

private theorem near_after_last_visit {a B : ℕ} {old : Set X} {v y : X}
    (hBound : D.boundComp old a B)
    (hPast : y = v ∨ ∃ w ∈ old, D.near a v w ∧ D.comp a old w y) :
    D.near (a + B) v y := by
  rcases hPast with rfl | ⟨w, _, hvw, hwy⟩
  · exact D.refl _ _
  · exact D.triangle hvw (hBound hwy)

/-- Collapsing consecutive visits to the old set gives a path in the added
set at the larger radius. The initial and final old stretches are retained. -/
theorem comp_union_decompose {a B : ℕ} {old added : Set X}
    (hBound : D.boundComp old a B) {x y : X}
    (h : D.comp a (old ∪ added) x y) :
    D.comp a old x y ∨
      ∃ u v : X, D.near (a + B) x u ∧ D.comp (a + B + a) added u v ∧
        (y = v ∨ ∃ w ∈ old, D.near a v w ∧ D.comp a old w y) := by
  rcases h with ⟨hx, h⟩
  induction h with
  | refl =>
      rcases hx with hx | hx
      · exact Or.inl (D.comp_refl hx)
      · exact Or.inr ⟨x, x, D.refl _ _, D.comp_refl hx, Or.inl rfl⟩
  | @tail y z _ hyz ih =>
      rcases ih with hOld | ⟨u, v, hxu, huv, hy⟩
      · rcases hyz.2.1 with hz | hz
        · exact Or.inl <| D.comp_trans hOld (D.comp_single (D.comp_end hOld) hz hyz.2.2)
        · have hxz := D.triangle (hBound hOld) hyz.2.2
          rw [Nat.add_comm B a] at hxz
          exact Or.inr ⟨z, z, hxz, D.comp_refl hz, Or.inl rfl⟩
      · by_cases hz : z ∈ added
        · have hvz := D.triangle (D.near_after_last_visit hBound hy) hyz.2.2
          exact Or.inr ⟨u, z, hxu, D.comp_trans huv
            (D.comp_single (D.comp_end huv) hz hvz), Or.inl rfl⟩
        · have hz' : z ∈ old := hyz.2.1.resolve_right hz
          refine Or.inr ⟨u, v, hxu, huv, Or.inr ?_⟩
          rcases hy with rfl | ⟨w, hw, hvw, hwy⟩
          · exact ⟨z, hz', hyz.2.2, D.comp_refl hz'⟩
          · exact ⟨w, hw, hvw, D.comp_trans hwy
              (D.comp_single (D.comp_end hwy) hz' hyz.2.2)⟩

theorem boundComp_union_of_added {a B C : ℕ} {old added : Set X}
    (hOld : D.boundComp old a B)
    (hAdded : D.boundComp added (a + B + a) C) :
    D.boundComp (old ∪ added) a (max B (C + 2 * (a + B))) := by
  intro x y hxy
  rcases D.comp_union_decompose hOld hxy with h | ⟨u, v, hxu, huv, hvy⟩
  · exact D.mono (le_max_left _ _) (hOld h)
  · have hh := D.triangle (D.triangle hxu (hAdded huv)) (D.near_after_last_visit hOld hvy)
    exact D.mono (by omega) hh

/-- A path that starts in an enlarged patch stays there if the exterior
boundary is removed and each internal component fits in the inner patch. -/
theorem comp_residual_stays_in_patch (P : BorelNear X)
    {a N C : ℕ} {z : X} {A Y residual : Set X}
    (hResidual : residual ⊆ Y)
    (hAvoid : Disjoint residual ((D.thicken A a \ A) ∩ (P.ball z (2 * N) ∩ Y)))
    (hSmall : C + a ≤ N)
    (hCompare : ∀ ⦃x y⦄, D.near (C + a) x y → P.near (C + a) x y)
    (hBound : D.boundComp (A ∩ P.ball z (2 * N)) a C)
    {x y : X} (hxA : x ∈ A) (hxBall : x ∈ P.ball z N)
    (hPath : D.comp a residual x y) :
    D.comp a (A ∩ P.ball z (2 * N)) x y := by
  rcases hPath with ⟨_, h⟩
  induction h with
  | refl => exact D.comp_refl ⟨hxA, P.mono (by omega) hxBall⟩
  | @tail v w _ hvw ih =>
      have hDist := D.triangle (hBound ih) hvw.2.2
      have hPatch : w ∈ P.ball z (2 * N) :=
        P.mono (by omega) (P.triangle hxBall (hCompare hDist))
      have hwA : w ∈ A := by
        by_contra hNot
        have hwB : w ∈ (D.thicken A a \ A) ∩ (P.ball z (2 * N) ∩ Y) :=
          ⟨⟨⟨v, (D.comp_end ih).1, D.symm _ hvw.2.2⟩, hNot⟩,
            hPatch, hResidual hvw.2.1⟩
        exact Set.disjoint_left.mp hAvoid hvw.2.1 hwB
      exact D.comp_trans ih (D.comp_single (D.comp_end ih) ⟨hwA, hPatch⟩ hvw.2.2)

end LocalHirschHyperfinite.BorelNear
