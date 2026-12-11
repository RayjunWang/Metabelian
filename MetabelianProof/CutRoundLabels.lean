import MetabelianProof.CutLabels

set_option autoImplicit false

namespace LocalHirschHyperfinite.BorelNear

open Set

variable {X : Type*} [MeasurableSpace X] (D : BorelNear X)

variable {I J : Type*} [Fintype J] [Nonempty J]

/-- A point is in a translated cell if some label sends it into a cell. -/
def translatedSupport (C : I → Set X) (act : J → X → X) : Set X :=
  {x | ∃ i j, act j x ∈ C i}

/-- If nearby points in the translated support always point to the same
cell, the labels alone control the diameter of every component. -/
theorem boundComp_translatedSupport {C : I → Set X} {act : J → X → X}
    {R N B : ℕ}
    (hN : 2 * (Fintype.card J * (B + R) + R) ≤ N)
    (hSep : ∀ ⦃x y i i' j j'⦄,
      act j x ∈ C i → act j' y ∈ C i' → D.near R x y → i = i')
    (hLocal : ∀ ⦃x y i j⦄,
      act j x ∈ C i → act j y ∈ C i → D.near N x y → D.near B x y) :
    D.boundComp (translatedSupport C act) R (Fintype.card J * (B + R)) := by
  classical
  let A := translatedSupport C act
  have hExists (x : A) : ∃ ij : I × J, act ij.2 (x : X) ∈ C ij.1 := by
    obtain ⟨i, j, hij⟩ := x.property
    exact ⟨(i, j), hij⟩
  let code (x : A) := (hExists x).choose
  have hCode (x : A) : act (code x).2 (x : X) ∈ C (code x).1 := (hExists x).choose_spec
  let label (x : X) : J := if hx : x ∈ A then (code ⟨x, hx⟩).2 else Classical.choice (inferInstance : Nonempty J)
  have hLabel (x : A) : label (x : X) = (code x).2 := by
    simp only [label, dif_pos x.property, Subtype.coe_eta]
  intro x y hxy
  have hx := D.comp_start hxy
  let i := (code ⟨x, hx⟩).1
  let U : Set X := {w | ∃ hw : w ∈ A, (code ⟨w, hw⟩).1 = i}
  have hSame : D.comp R U x y := by
    rcases hxy with ⟨_, hh⟩
    induction hh with
    | refl => exact D.comp_refl ⟨hx, rfl⟩
    | @tail a b _ e ih =>
        obtain ⟨ha, hei⟩ := D.comp_end ih
        have h := hSep (hCode ⟨a, ha⟩) (hCode ⟨b, e.2.1⟩) e.2.2
        exact D.comp_trans ih (D.comp_single (D.comp_end ih) ⟨e.2.1, h.symm.trans hei⟩ e.2.2)
  refine D.boundComp_of_local_label_diameters label hN ?_ hSame
  rintro a b ⟨ha, hea⟩ ⟨hb, heb⟩ heq hab
  have hLab : (code ⟨a, ha⟩).2 = (code ⟨b, hb⟩).2 :=
    (hLabel ⟨a, ha⟩).symm.trans (heq.trans (hLabel ⟨b, hb⟩))
  have hca : act (code ⟨a, ha⟩).2 a ∈ C i := by
    rw [← hea]
    exact hCode ⟨a, ha⟩
  have hcb : act (code ⟨a, ha⟩).2 b ∈ C i := by
    rw [hLab, ← heb]
    exact hCode ⟨b, hb⟩
  exact hLocal hca hcb hab

end LocalHirschHyperfinite.BorelNear
