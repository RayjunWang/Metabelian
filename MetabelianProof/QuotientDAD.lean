import HirschProof.IntegerLatticePacking
import MetabelianProof.PaletteBox
import MetabelianProof.PaletteLocality
import Definitions.Def_MetabelianCovers
import Mathlib.GroupTheory.Finiteness

set_option autoImplicit false
noncomputable section

open scoped IsMulCommutative

namespace MetabelianHyperfinite

open LocalHirschHyperfinite

private def integerLift {B : Type*} [CommGroup B] {e : ℕ}
    (a : Fin e → B) : Multiplicative (Fin e → ℤ) →* B where
  toFun v := PaletteBox.eval a (Multiplicative.toAdd v)
  map_one' := PaletteBox.eval_zero a
  map_mul' _ _ := PaletteBox.eval_add _ _ _

/-- A finite generating set of an abelian group gives a surjection from an
integer lattice of finite rank. -/
theorem exists_surjective_integerLift (B : Type*) [CommGroup B] [Group.FG B] :
    ∃ e : ℕ, ∃ f : Multiplicative (Fin e → ℤ) →* B, Function.Surjective f := by
  classical
  obtain ⟨S,hS⟩ := Group.fg_def.mp (inferInstance : Group.FG B)
  let a (i : Fin S.card) : B := (layerEnum S i).val
  let f := integerLift a
  have hContain : (S : Set B) ⊆ f.range := by
    intro x hx
    let i : Fin S.card := (layerEnum S).symm ⟨x,hx⟩
    refine ⟨Multiplicative.ofAdd (Pi.single i 1), ?_⟩
    change PaletteBox.eval a (Pi.single i 1) = x
    rw [PaletteBox.eval_single]
    simp [a,i]
  have hTop := (Subgroup.closure_le f.range).mpr hContain
  rw [hS] at hTop
  exact ⟨S.card,f,fun x => hTop (show x ∈ (⊤ : Subgroup B) by simp)⟩

/-- All homomorphic images of a fixed finitely generated abelian group have a
common compact clopen dynamic dimension bound. -/
theorem compactClopenDADLE_of_surjective_image (B : Type*) [CommGroup B] [Group.FG B] :
    ∃ e : ℕ, ∀ (H : Type*) [Group H] (f : B →* H), Function.Surjective f →
      CompactClopenDADLE H (6^e) := by
  obtain ⟨e,g,hg⟩ := exists_surjective_integerLift B
  refine ⟨e, fun H _ f hf => compactClopenDADLE_of_integerLifts ?_⟩
  intro K
  exact ⟨f.comp g, fun x _ => hf.comp hg x⟩

theorem QuotientStages.exists_stageDADBound {G : Type*} [Group G] {A : Subgroup G} [A.Normal]
    [IsMulCommutative (G ⧸ A)] (Q : QuotientStages G A) (n : ℕ) :
    ∃ e : ℕ, ∀ P : Subgroup (Q.stage n), CompactClopenDADLE ((Q.stage n) ⧸ P) (6^e) := by
  letI : Group.FG (Q.stage n) := (Group.fg_iff_subgroup_fg (Q.stage n)).mpr (Q.finitelyGenerated n)
  obtain ⟨e,he⟩ := compactClopenDADLE_of_surjective_image (Q.stage n)
  exact ⟨e, fun P => he _ (QuotientGroup.mk' P) (QuotientGroup.mk'_surjective P)⟩

end MetabelianHyperfinite
