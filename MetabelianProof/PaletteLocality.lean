import MetabelianProof.PaletteCompression
import MetabelianProof.PaletteExtension
import MetabelianProof.PaletteWords

set_option autoImplicit false
noncomputable section

namespace LocalHirschHyperfinite.FiniteNeighborColoring

variable {X Y : Type*} {d p : ℕ}

/-- Four bit-compression rounds followed by greedy coloring on the compressed palette. -/
def fourRoundColor (edge : Fin d → X → X) (q : X → Fin p) : X → Fin (d+1) :=
  compress edge (bitCompress edge q)

def localRadius (d p : ℕ) : ℕ := compressedRadius d (bitPalette d p) + 1

theorem fourRoundColor_proper (edge : Fin d → X → X) (hs : Symmetric edge)
    {q : X → Fin p} (hq : Proper edge q) : Proper edge (fourRoundColor edge q) :=
  compress_proper edge hs (bitCompress_proper edge hq)

theorem fourRoundColor_local {edge : Fin d → X → X} {edge' : Fin d → Y → Y}
    {q : X → Fin p} {q' : Y → Fin p} {x : X} {y : Y}
    (h : AgreeOnBall edge edge' q q' x y (localRadius d p)) :
    fourRoundColor edge q x = fourRoundColor edge' q' y :=
  compress_local edge edge' _ _ x y (agree_bitCompress h)

theorem fourRoundColor_measurable_family {A : Type*} [MeasurableSpace A]
    (edge : Fin d → X → X) {q : A → X → Fin p}
    (hq : ∀ x, Measurable (fun a => q a x)) (x : X) :
    Measurable (fun a => fourRoundColor edge (q a) x) :=
  compress_measurable_family edge (bitCompress_measurable_family edge hq) x

end LocalHirschHyperfinite.FiniteNeighborColoring

namespace MetabelianHyperfinite

open LocalHirschHyperfinite.FiniteNeighborColoring

variable {G : Type*} [Group G] {p : ℕ}

/-- Fixed enumeration of the moves for a Cayley graph layer. -/
def layerEnum (U : Finset G) : Fin U.card ≃ U :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm

def layerEdge (U : Finset G) (i : Fin U.card) (x : G) : G := (layerEnum U i).val * x

theorem layerEdge_symmetric (U : Finset G) (hU : ∀ a ∈ U, a⁻¹ ∈ U) :
    Symmetric (layerEdge U) := by
  intro i x _
  let a := layerEnum U i
  let j := (layerEnum U).symm ⟨a.val⁻¹, hU _ a.prop⟩
  refine ⟨j, ?_⟩
  unfold layerEdge
  rw [Equiv.apply_symm_apply]
  exact inv_mul_cancel_left a.val x

/-- Normalize a chart layer with a rule commuting with right translation. -/
def layerNormalize (U : Finset G) (q : G → Fin p) : G → Fin (U.card+1) :=
  fourRoundColor (layerEdge U) q

theorem follow_layerEdge (U : Finset G) (w : List (Fin U.card)) :
    ∃ t, PaletteWord.IsWord U w.length t ∧ ∀ x, follow (layerEdge U) w x = t*x := by
  induction w with
  | nil => exact ⟨1, PaletteWord.word_one U 0, fun x => (one_mul x).symm⟩
  | cons i w ih =>
    obtain ⟨t, ht, hx⟩ := ih
    let a := layerEnum U i
    have ha : PaletteWord.IsWord U 1 a.val :=
      ⟨[a.val], by simp, by simp [a.prop], by simp⟩
    exact ⟨t*a.val, PaletteWord.word_mul ht ha,
      fun x => by rw [follow, hx, layerEdge, mul_assoc]⟩

theorem layerNormalize_agree (U : Finset G) (q q' : G → Fin p) (x y : G)
    (h : ∀ t ∈ PaletteWord.ball U (localRadius U.card p), q (t*x) = q' (t*y)) :
    layerNormalize U q x = layerNormalize U q' y := by
  apply fourRoundColor_local
  intro w hw
  obtain ⟨t, ht, hx⟩ := follow_layerEdge U w
  rw [hx, hx]
  exact h t ((PaletteWord.mem_ball _ _ _).mpr (PaletteWord.word_mono (fun _ h => h) hw ht))

theorem layerNormalize_right_mul (U : Finset G) (q : G → Fin p) (x g : G) :
    layerNormalize U (fun t => q (t*g)) x = layerNormalize U q (x*g) :=
  layerNormalize_agree U _ _ _ _ (fun t _ => congrArg q (mul_assoc t x g))

theorem layerNormalize_measurable_family {A : Type*} [MeasurableSpace A]
    (U : Finset G) {q : A → G → Fin p}
    (hq : ∀ x, Measurable (fun a => q a x)) (x : G) :
    Measurable (fun a => layerNormalize U (q a) x) :=
  fourRoundColor_measurable_family (layerEdge U) hq x

theorem layerProperOn_iff (U : Finset G) (D : Set G) (q : G → Fin p) :
    ProperOn (layerEdge U) D q ↔
      ∀ a ∈ U, a ≠ 1 → ∀ x ∈ D, a*x ∈ D → q x ≠ q (a*x) := by
  constructor
  · intro h a ha ha1 x hx hax
    let i := (layerEnum U).symm ⟨a,ha⟩
    have hi : layerEdge U i x = a*x := by simp [layerEdge, i]
    have hn : a*x ≠ x := fun e => ha1 (mul_right_cancel (e.trans (one_mul x).symm))
    exact hi ▸ h i x hx (hi.symm ▸ hax) (hi.symm ▸ hn)
  · intro h i x hx hix hi
    let a := layerEnum U i
    have ha : a.val ≠ 1 := by
      intro hh
      exact hi (show a.val*x = x by rw [hh, one_mul])
    exact h a.val a.prop ha x hx hix

/-- The output chart separates edges whose endpoints have all necessary input
coordinates in the proper part of the chart. -/
theorem layerNormalize_proper_on [Countable G] (U : Finset G)
    (hU : ∀ a ∈ U, a⁻¹ ∈ U) (hp : U.card+1 ≤ p)
    (D : Set G) (q : G → Fin p) (hq : ProperOn (layerEdge U) D q)
    {a x : G} (ha : a ∈ U) (ha1 : a ≠ 1)
    (hx : ∀ t ∈ PaletteWord.ball U (localRadius U.card p), t*x ∈ D)
    (hax : ∀ t ∈ PaletteWord.ball U (localRadius U.card p), t*(a*x) ∈ D) :
    layerNormalize U q x ≠ layerNormalize U q (a*x) := by
  have hs := layerEdge_symmetric U hU
  obtain ⟨q', hq', hEq⟩ := extend_properOn (layerEdge U) hs hp D q hq
  rw [layerNormalize_agree U q q' x x (fun t ht => (hEq _ (hx t ht)).symm),
      layerNormalize_agree U q q' (a*x) (a*x) (fun t ht => (hEq _ (hax t ht)).symm)]
  have hProper := fourRoundColor_proper (layerEdge U) hs hq'
  let i := (layerEnum U).symm ⟨a,ha⟩
  have hi : layerEdge U i x = a*x := by simp [layerEdge, i]
  have hn : a*x ≠ x := fun e => ha1 (mul_right_cancel (e.trans (one_mul x).symm))
  exact hi ▸ hProper i x (hi.symm ▸ hn)

end MetabelianHyperfinite
