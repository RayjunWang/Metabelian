import MetabelianProof.CutPaths

set_option autoImplicit false

namespace LocalHirschHyperfinite.BorelNear

open Set

variable {X : Type*} [MeasurableSpace X] (D : BorelNear X)

private def labelGraph {I : Type*} (c : X → I) (U : Set X) (r : ℕ) :
    SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x ∈ U, ∃ y ∈ U, c x = i ∧ c y = j ∧ D.near r x y
  symm := ⟨by
    rintro i j ⟨hne, x, hx, y, hy, hix, hjy, hxy⟩
    exact ⟨hne.symm, y, hy, x, hx, hjy, hix, D.symm _ hxy⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem walk_labelGraph {I : Type*} (c : X → I) {U : Set X}
    {r : ℕ} {x y : X} (h : D.comp r U x y) :
    Nonempty ((D.labelGraph c U r).Walk (c x) (c y)) := by
  rcases h with ⟨_, h⟩
  induction h with
  | refl => exact ⟨.nil⟩
  | @tail a b _ e ih =>
      by_cases hEq : c a = c b
      · simpa only [hEq] using ih
      · obtain ⟨w⟩ := ih
        exact ⟨w.concat ⟨hEq, a, e.1, b, e.2.1, rfl, rfl, e.2.2⟩⟩

private theorem near_of_labelWalk {I : Type*} {c : X → I} {U : Set X} {r C : ℕ}
    (hClose : ∀ ⦃x y⦄, x ∈ U → y ∈ U → c x = c y → D.near C x y)
    {i j : I} (w : (D.labelGraph c U r).Walk i j) {x y : X}
    (hx : x ∈ U) (hy : y ∈ U) (hxi : c x = i) (hyj : c y = j) :
    D.near ((C + r) * w.length + C) x y := by
  induction w generalizing x with
  | nil => simpa using hClose hx hy (hxi.trans hyj.symm)
  | @cons i j k e w ih =>
      obtain ⟨_, a, ha, b, hb, hai, hbj, hab⟩ := e
      have hxa := hClose hx ha (hxi.trans hai.symm)
      have hby := ih hb hbj hyj
      have hxy := D.triangle (D.triangle hxa hab) hby
      change D.near ((C + r) * (w.length + 1) + C) x y
      rw [Nat.mul_succ]
      convert hxy using 1 <;> omega

/-- Measure the diameter of a component by walking only through the finite
set of labels. Each visit to one label costs at most its diameter. -/
theorem boundComp_of_label_diameters {I : Type*} [Fintype I]
    (c : X → I) {U : Set X} {r C : ℕ}
    (hClose : ∀ ⦃x y⦄, x ∈ U → y ∈ U → c x = c y → D.near C x y) :
    D.boundComp U r (Fintype.card I * (C + r)) := by
  classical
  intro x y hxy
  obtain ⟨w⟩ := D.walk_labelGraph c hxy
  have hLen : w.bypass.length + 1 ≤ Fintype.card I :=
    w.bypass_isPath.length_lt
  have hnear := D.near_of_labelWalk hClose w.bypass (D.comp_start hxy) (D.comp_end hxy) rfl rfl
  apply D.mono _ hnear
  calc
    (C + r) * w.bypass.length + C ≤ (C + r) * w.bypass.length + (C + r) := by omega
    _ = (C + r) * (w.bypass.length + 1) := (Nat.mul_succ ..).symm
    _ ≤ (C + r) * Fintype.card I := Nat.mul_le_mul_left _ hLen
    _ = Fintype.card I * (C + r) := Nat.mul_comm ..

/-- If same-label distances are small whenever the points are within
a threshold, a path cannot first escape the diameter bound. -/
theorem boundComp_of_local_label_diameters {I : Type*} [Fintype I]
    (c : X → I) {U : Set X} {r C N : ℕ}
    (hN : 2 * (Fintype.card I * (C + r) + r) ≤ N)
    (hClose : ∀ ⦃x y⦄, x ∈ U → y ∈ U → c x = c y → D.near N x y → D.near C x y) :
    D.boundComp U r (Fintype.card I * (C + r)) := by
  intro x y h
  let K := Fintype.card I * (C + r)
  let V := U ∩ D.ball x (K + r)
  have hBound : D.boundComp V r K := by
    apply D.boundComp_of_label_diameters c
    intro a b ha hb heq
    exact hClose ha.1 hb.1 heq <| D.mono (by omega)
      (D.triangle (D.symm _ ha.2) hb.2)
  have hV : D.comp r V x y := by
    rcases h with ⟨hx, h⟩
    induction h with
    | refl => exact D.comp_refl ⟨hx, D.refl _ _⟩
    | @tail a b _ e ih =>
        have hb : b ∈ V := ⟨e.2.1, D.triangle (hBound ih) e.2.2⟩
        exact D.comp_trans ih (D.comp_single (D.comp_end ih) hb e.2.2)
  exact hBound hV

end LocalHirschHyperfinite.BorelNear
