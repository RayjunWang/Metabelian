import MetabelianProof.CutCubes
import MetabelianProof.CutPaths
import MetabelianProof.CutRoundLabels

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set LocalHirschHyperfinite

variable {X I : Type*} [MeasurableSpace X]

/-- The part of a coordinate cube in the chart of a center. -/
def patch (P : BorelNear X) (N p : ℕ) (coord : X → X → I → ℤ) (z : X) (c : I → ℤ) :
    Set X :=
  P.ball z (4 * N) ∩ {x | InCube p 0 c (coord z x)}

/-- The exterior wall of the enlarged patch, cut off in the central ball. -/
def wall (D P : BorelNear X) (a N p : ℕ) (old Y : Set X)
    (coord : X → X → I → ℤ) (z : X) (c : I → ℤ) : Set X :=
  let A := D.absorb a old (patch P N p coord z c)
  (D.thicken A a \ A) ∩ (P.ball z (2 * N) ∩ Y)

theorem wall_subset_patchBall {D P : BorelNear X} {a N p : ℕ} {old Y : Set X}
    {coord : X → X → I → ℤ} {z x : X} {c : I → ℤ}
    (h : x ∈ wall D P a N p old Y coord z c) : x ∈ P.ball z (2 * N) :=
  h.2.1

theorem wall_subset_domain {D P : BorelNear X} {a N p : ℕ} {old Y : Set X}
    {coord : X → X → I → ℤ} {z x : X} {c : I → ℤ}
    (h : x ∈ wall D P a N p old Y coord z c) : x ∈ Y :=
  h.2.2

theorem wall_avoids_old {D P : BorelNear X} {a N p : ℕ} {old Y : Set X}
    {coord : X → X → I → ℤ} {z : X} {c : I → ℤ} :
    Disjoint old (wall D P a N p old Y coord z c) :=
  (D.disjoint_old_exterior).mono_right inter_subset_left

theorem near_of_two_wall_points {D P : BorelNear X} {a N p : ℕ} {old Y : Set X}
    {coord : X → X → I → ℤ} {z x y : X} {c : I → ℤ}
    (hx : x ∈ wall D P a N p old Y coord z c)
    (hy : y ∈ wall D P a N p old Y coord z c) : P.near (4 * N) x y :=
  P.mono (by omega) (P.triangle (P.symm _ hx.2.1) hy.2.1)

theorem inCube_of_enlargedPatch {D P : BorelNear X} {a N p B E : ℕ}
    {old : Set X} {coord : X → X → I → ℤ} {z x : X} {c : I → ℤ}
    (hOld : D.boundComp old a B)
    (hMove : ∀ ⦃u v⦄, u ∈ P.ball z (4 * N) → v ∈ P.ball z (4 * N) →
      D.near (B + 2 * a) u v → Close E (coord z u) (coord z v))
    (hx : x ∈ D.thicken (D.absorb a old (patch P N p coord z c)) a)
    (hxBall : x ∈ P.ball z (2 * N)) :
    InCube p E c (coord z x) := by
  obtain ⟨y, hy, hxy⟩ := D.thicken_absorb_subset_thicken hOld hx
  have h := hMove hy.1 (P.mono (by omega) hxBall) (D.symm _ hxy)
  simpa only [Nat.zero_add] using inCube_enlarge hy.2 h

variable {J : Type*} [Fintype J] [Nonempty J]

/-- The cells of a fixed color and parity in one processing step. -/
abbrev WallIndex (Z : Set X) (par : I → ℤ) :=
  Z × {c : I → ℤ // SameParity par c}

theorem one_step {D P : BorelNear X} {a N p B E E' C : ℕ}
    {old Y Z : Set X} {coord : X → X → I → ℤ} {par : I → ℤ}
    {act : J → X → X}
    (hOld : D.boundComp old a B)
    (hSmall : 2 * (Fintype.card J * (C + (B + 2 * a)) + (B + 2 * a)) ≤ N)
    (hMargin : 2 * E + E' < p)
    (hMove : ∀ ⦃z u v⦄, z ∈ Z → u ∈ P.ball z (4 * N) → v ∈ P.ball z (4 * N) →
      D.near (B + 2 * a) u v → Close E (coord z u) (coord z v))
    (hCross : ∀ ⦃s t x y z z'⦄, z ∈ Z → z' ∈ Z →
      act s x ∈ P.ball z (2 * N) → act t y ∈ P.ball z' (2 * N) →
      act s x ∈ Y → act t y ∈ Y → D.near (B + 2 * a) x y →
      z = z' ∧ Close E' (coord z (act s x)) (coord z' (act t y)))
    (hLocal : ∀ ⦃s x y z⦄, z ∈ Z →
      act s x ∈ P.ball z (2 * N) → act s y ∈ P.ball z (2 * N) →
      Close (p + 2 * E) (coord z (act s x)) (coord z (act s y)) →
      D.near N x y → D.near C x y) :
    let U : WallIndex Z par → Set X :=
      fun i => wall D P a N p old Y coord i.1 i.2
    (∀ ⦃s t x y i i'⦄, act s x ∈ U i → act t y ∈ U i' →
        D.near (B + 2 * a) x y → i = i') ∧
    D.boundComp (old ∪ BorelNear.translatedSupport U act) a
      (max B (Fintype.card J * (C + (B + 2 * a)) + 2 * (a + B))) := by
  let U : WallIndex Z par → Set X := fun i => wall D P a N p old Y coord i.1 i.2
  have hEnlarge (s : J) (x : X) (i : WallIndex Z par) (h : act s x ∈ U i) :
      InCube p E i.2 (coord i.1 (act s x)) :=
    inCube_of_enlargedPatch (P := P) (N := N) hOld
      (fun _ _ => hMove i.1.property) h.1.1 h.2.1
  have hSep : ∀ ⦃x y i i' s t⦄, act s x ∈ U i → act t y ∈ U i' →
      D.near (B + 2 * a) x y → i = i' := by
    rintro x y ⟨⟨z, hz⟩, ⟨c, hc⟩⟩ ⟨⟨z', hz'⟩, ⟨c', hc'⟩⟩ s t hx hy hxy
    obtain ⟨he, hclose⟩ := hCross hz hz' hx.2.1 hy.2.1 hx.2.2 hy.2.2 hxy
    subst z'
    have hPar : SameParity c c' := fun i => (hc i).symm.trans (hc' i)
    have hcEq : c = c' := cube_eq_of_close_of_sameParity hMargin
      (hEnlarge s x _ hx) (hEnlarge t y _ hy) hPar hclose
    subst c'
    rfl
  have hLocal' : ∀ ⦃x y i s⦄, act s x ∈ U i → act s y ∈ U i →
      D.near N x y → D.near C x y := by
    intro x y i s hx hy hxy
    exact hLocal i.1.property hx.2.1 hy.2.1
      (close_of_sameCube (hEnlarge s x i hx) (hEnlarge s y i hy)) hxy
  have hAdded := D.boundComp_translatedSupport hSmall hSep hLocal'
  exact ⟨fun _ _ _ _ _ _ hx hy hxy => hSep hx hy hxy, D.boundComp_union_of_added hOld
    (D.boundComp_mono subset_rfl (by omega) le_rfl hAdded)⟩

theorem bound_residual_at_center {D P : BorelNear X} {a N p B E C : ℕ}
    {old Y residual : Set X} {coord : X → X → I → ℤ} {z x y : X} {c : I → ℤ}
    (hOld : D.boundComp old a B) (hp : 0 < p) (hSmall : C + a ≤ N)
    (hCompare : ∀ ⦃u v⦄, D.near (C + a) u v → P.near (C + a) u v)
    (hMove : ∀ ⦃u v⦄, u ∈ P.ball z (4 * N) → v ∈ P.ball z (4 * N) →
      D.near (B + 2 * a) u v → Close E (coord z u) (coord z v))
    (hInternal : ∀ ⦃u v⦄, D.comp a (P.ball z (2 * N)) u v →
      Close (p + 2 * E) (coord z u) (coord z v) → D.near C u v)
    (hY : residual ⊆ Y)
    (hAvoid : Disjoint residual (wall D P a N p old Y coord z c))
    (hx : x ∈ P.ball z N) (hc : c = cubeOf p (coord z x))
    (hPath : D.comp a residual x y) : D.near C x y := by
  let A := D.absorb a old (patch P N p coord z c)
  have hxA : x ∈ A :=
    D.subset_absorb a old _ ⟨P.mono (by omega) hx, hc ▸ inCube_cubeOf hp (coord z x)⟩
  have hBound : D.boundComp (A ∩ P.ball z (2 * N)) a C := by
    intro u v huv
    have hu := D.comp_start huv
    have hv := D.comp_end huv
    have hu' := inCube_of_enlargedPatch hOld hMove (D.subset_thicken A a hu.1) hu.2
    have hv' := inCube_of_enlargedPatch hOld hMove (D.subset_thicken A a hv.1) hv.2
    exact hInternal (D.comp_mono inter_subset_right le_rfl huv) (close_of_sameCube hu' hv')
  exact hBound (D.comp_residual_stays_in_patch P hY hAvoid hSmall hCompare hBound hxA hx hPath)

end MetabelianHyperfinite.Cut
