import MetabelianProof.CutState

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set LocalHirschHyperfinite

variable {G X I : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X] [Finite I]

theorem add_walls {D P : BorelNear X} {a N p B E E' C : ℕ}
    {S : Finset G} {Y Z : Set X} {A : Set G}
    (F : State D a Y S A (I → Fin 2) B)
    (hS1 : 1 ∈ S) (hSinv : ∀ g ∈ S, g⁻¹ ∈ S)
    (hY : MeasurableSet Y) (hZ : MeasurableSet Z)
    {coord : X → X → I → ℤ} (hCoord : Measurable (fun q : X × X => coord q.1 q.2))
    {L : Finset G} (hL : ∀ g ∈ L, g ∈ A)
    (hCenter : ∀ ⦃z x⦄, P.near (2 * N) z x → moveRel (univ : Set G) x z)
    (hLMove : ∀ ⦃x y⦄, P.near (4 * N) x y → moveRel (L : Set G) x y)
    (hSmall : 2 * (S.card * (C + (B + 2 * a)) + (B + 2 * a)) ≤ N)
    (hSmall' : C + a ≤ N) (hMargin : 2 * E + E' < p)
    (hCompare : ∀ ⦃u v⦄, D.near (C + a) u v → P.near (C + a) u v)
    (hMove : ∀ ⦃z u v⦄, z ∈ Z → u ∈ P.ball z (4 * N) → v ∈ P.ball z (4 * N) →
      D.near (B + 2 * a) u v → Close E (coord z u) (coord z v))
    (hCross : ∀ ⦃s t : S⦄ ⦃x y z z'⦄, z ∈ Z → z' ∈ Z →
      s.val • x ∈ P.ball z (2 * N) → t.val • y ∈ P.ball z' (2 * N) →
      s.val • x ∈ Y → t.val • y ∈ Y → D.near (B + 2 * a) x y →
      z = z' ∧ Close E' (coord z (s.val • x)) (coord z' (t.val • y)))
    (hLocal : ∀ ⦃s : S⦄ ⦃x y z⦄, z ∈ Z →
      s.val • x ∈ P.ball z (2 * N) → s.val • y ∈ P.ball z (2 * N) →
      Close (p + 2 * E) (coord z (s.val • x)) (coord z (s.val • y)) →
      D.near N x y → D.near C x y)
    (hInternal : ∀ ⦃z u v⦄, z ∈ Z → D.comp a (P.ball z (2 * N)) u v →
      Close (p + 2 * E) (coord z u) (coord z v) → D.near C u v) :
    ∃ F' : State D a Y S A (I → Fin 2) (max B (S.card * (C + (B + 2 * a)) + 2 * (a + B))),
      (∀ j, (F.families j).support ⊆ (F'.families j).support) ∧
      F'.Protects (⋃ z ∈ Z, P.ball z N) C := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  letI : Nonempty S := ⟨⟨1, hS1⟩⟩
  let idS : S := ⟨1, hS1⟩
  let act (s : S) (x : X) := (s : G) • x
  let old (j : I → Fin 2) := translated (fun s : S => (s : G)) (F.families j).support
  let U (j : I → Fin 2) (z : X) (c : I → ℤ) : Set X :=
    {x | z ∈ Z ∧ SameParity (parityCoords j) c ∧ x ∈ wall D P a N p (old j) Y coord z c}
  have hOld (j : I → Fin 2) : MeasurableSet (old j) := by
    have he : old j = ⋃ s : S, (fun x : X => s.val • x) ⁻¹' (F.families j).support := by
      ext x
      simp [old, translated]
    rw [he]
    exact MeasurableSet.iUnion (fun s => (F.families j).measurable_support.preimage
      (measurable_const_smul s.val))
  have hStage (j : I → Fin 2) :=
    one_step (J := S) (par := parityCoords j) (act := act) (F.bounded j)
      (by simpa only [Fintype.card_coe] using hSmall) hMargin hMove hCross hLocal
  have hCells (j : I → Fin 2) :=
    exists_cellFamily_of_centered_sets (U j) L
      (fun c => (hZ.preimage measurable_fst).inter ((MeasurableSet.const _).inter
        (measurableSet_wall_graph (hOld j) hY hCoord c)))
      (fun _ _ _ hx => hCenter (wall_subset_patchBall hx.2.2))
      (by
        intro x z z' c c' hx hy
        have hh := (hStage j).1 (s := idS) (t := idS)
          (i := (⟨z, hx.1⟩, ⟨c, hx.2.1⟩)) (i' := (⟨z', hy.1⟩, ⟨c', hy.2.1⟩))
          (x := x) (y := x) (by simpa only [act, idS, one_smul] using hx.2.2)
          (by simpa only [act, idS, one_smul] using hy.2.2) (D.refl _ x)
        exact ⟨congrArg (fun i : WallIndex Z (parityCoords j) => i.1.val) hh,
          congrArg (fun i : WallIndex Z (parityCoords j) => i.2.val) hh⟩)
      (fun _ _ _ _ hx hy => hLMove (near_of_two_wall_points hx.2.2 hy.2.2))
  choose H hH using hCells
  have hAvoid (j : I → Fin 2) : Disjoint (old j) (H j).support := by
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨z, c, _, _, hwall⟩ := (hH j).1 x |>.mp hx'
    exact Set.disjoint_left.mp wall_avoids_old hx hwall
  have hDisj (j : I → Fin 2) : Disjoint (F.families j).support (H j).support :=
    (hAvoid j).mono_left (subset_translated idS rfl _)
  have hHSep (j : I → Fin 2) : (H j).Separated (moveRel (S : Set G)) := by
    intro x y hx hy hxy
    obtain ⟨z, c, hxZ, hxC, hxW⟩ := (hH j).1 x |>.mp hx
    obtain ⟨z', c', hyZ, hyC, hyW⟩ := (hH j).1 y |>.mp hy
    obtain ⟨s, hs, rfl⟩ := hxy
    have hh := (hStage j).1 (s := idS) (t := ⟨s, hs⟩)
      (x := x) (y := x)
      (i := (⟨z, hxZ⟩, ⟨c, hxC⟩)) (i' := (⟨z', hyZ⟩, ⟨c', hyC⟩))
      (by simpa only [act, idS, one_smul] using hxW) hyW (D.refl _ x)
    have hZ' := congrArg (fun i : WallIndex Z (parityCoords j) => i.1.val) hh
    have hC' := congrArg (fun i : WallIndex Z (parityCoords j) => i.2.val) hh
    change z = z' at hZ'
    change c = c' at hC'
    subst z'
    subst c'
    exact ((hH j).2 _ _).mpr ⟨z, c, ⟨hxZ, hxC, hxW⟩, ⟨hyZ, hyC, hyW⟩⟩
  have hHEq (j : I → Fin 2) :
      translated (fun s : S => (s : G)) (H j).support =
      BorelNear.translatedSupport
        (fun i : WallIndex Z (parityCoords j) => wall D P a N p (old j) Y coord i.1 i.2) act := by
    ext x
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨z, c, hz, hc, hU⟩ := (hH j).1 _ |>.mp hs
      exact ⟨(⟨z, hz⟩, ⟨c, hc⟩), s, hU⟩
    · rintro ⟨⟨⟨z, hz⟩, ⟨c, hc⟩⟩, s, hs⟩
      exact ⟨s, ((hH j).1 _).mpr ⟨z, c, hz, hc, hs⟩⟩
  let F' : State D a Y S A (I → Fin 2) (max B (S.card * (C + (B + 2 * a)) + 2 * (a + B))) := {
    families := fun j => overlay (F.families j) (H j) (hDisj j)
    labels := F.labels ∪ L
    labels_mem := by
      intro g hg
      rcases Finset.mem_union.mp hg with h | h
      · exact F.labels_mem _ h
      · exact hL _ h
    support_subset := by
      rintro j x (hx | hx)
      · exact F.support_subset j hx
      · obtain ⟨_, _, _, _, hx⟩ := ((hH j).1 x).mp hx
        exact wall_subset_domain hx
    separated := fun j => overlay_separated (F.separated j) (hHSep j)
      (fun _ _ hx hy ⟨s, hs, hxy⟩ => Set.disjoint_left.mp (hAvoid j)
        ⟨⟨s⁻¹, hSinv s hs⟩, by rwa [← hxy, inv_smul_smul]⟩ hy) hSinv
    moves := by
      intro j x y h
      refine overlay_move (F := F.families j) (H := H j) (B := F.labels) (C := L)
        (fun _ _ hh => F.moves j hh) ?_ h
      intro u v hh
      obtain ⟨_, _, hx, hy⟩ := ((hH j).2 _ _).mp hh
      exact hLMove (near_of_two_wall_points hx.2.2 hy.2.2)
    bounded := by
      intro j
      rw [translated_overlay, hHEq]
      simpa only [Fintype.card_coe] using (hStage j).2 }
  refine ⟨F', fun _ => subset_union_left, ?_⟩
  intro x y hx hxy
  obtain ⟨z, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hz, hBall⟩ := Set.mem_iUnion.mp hx
  let c := cubeOf p (coord z x)
  let j := parity c
  have hDis : Disjoint F'.uncovered (wall D P a N p (old j) Y coord z c) := by
    rw [Set.disjoint_left]
    intro w hw hWall
    have hHmem : w ∈ (H j).support :=
      ((hH j).1 w).mpr ⟨z, c, hz, sameParity_parity c, hWall⟩
    exact hw.2 (Set.mem_iUnion.mpr ⟨j, Or.inr hHmem⟩)
  exact bound_residual_at_center (F.bounded j) (by omega) hSmall' hCompare
    (fun _ _ => hMove hz) (fun _ _ => hInternal hz) Set.sdiff_subset hDis hBall rfl hxy

end MetabelianHyperfinite.Cut
