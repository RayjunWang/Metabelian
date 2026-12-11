import MetabelianProof.CutRound
import MetabelianProof.CoreRelations

set_option autoImplicit false

namespace LocalHirschHyperfinite.BorelNear

open Set

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] [MeasurableEq T]

/-- Keep a parameter fixed along every move, so Borel constructions can be used
simultaneously for all values of the parameter. -/
def withParameter (D : BorelNear X) : BorelNear (T × X) where
  near r x y := x.1 = y.1 ∧ D.near r x.2 y.2
  refl r x := ⟨rfl, D.refl r x.2⟩
  symm := by
    intro r x y h
    exact ⟨h.1.symm, D.symm r h.2⟩
  mono := by
    intro r s hrs x y h
    exact ⟨h.1, D.mono hrs h.2⟩
  triangle h h' := ⟨h.1.trans h'.1, D.triangle h.2 h'.2⟩
  zero h := Prod.ext h.1 (D.zero h.2)
  borel r :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
      ((D.borel r).preimage ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  moves i x := (x.1, D.moves i x.2)
  measurable_moves i := measurable_fst.prodMk ((D.measurable_moves i).comp measurable_snd)
  moves_cover := by
    rintro r ⟨t, x⟩ ⟨t', y⟩ ⟨h, h'⟩
    obtain ⟨i, hi⟩ := D.moves_cover h'
    exact ⟨i, Prod.ext h hi⟩
  uniformly_finite := by
    classical
    intro r
    obtain ⟨N, hN⟩ := D.uniformly_finite r
    refine ⟨N, ?_⟩
    rintro ⟨t, x⟩
    obtain ⟨S, hS, hcov⟩ := hN x
    refine ⟨S.image (t, ·), Finset.card_image_le.trans hS, ?_⟩
    rintro ⟨u, y⟩ ⟨h, h'⟩
    exact Finset.mem_image.mpr ⟨y, hcov y h', Prod.ext h rfl⟩

theorem comp_withParameter_iff (D : BorelNear X) {A : Set (T × X)}
    {r : ℕ} {t u : T} {x y : X} :
    D.withParameter.comp r A (t, x) (u, y) ↔
      t = u ∧ D.comp r {w | (t, w) ∈ A} x y := by
  constructor
  · rintro ⟨hx, h⟩
    have hAux (b : T × X) (hb : Relation.ReflTransGen (D.withParameter.edge r A) (t, x) b) :
        t = b.1 ∧ D.comp r {w | (t, w) ∈ A} x b.2 := by
      induction hb with
      | refl => exact ⟨rfl, D.comp_refl hx⟩
      | @tail v w _ e ih =>
        have he := ih.1.trans e.2.2.1
        refine ⟨he, D.comp_trans ih.2 (D.comp_single (D.comp_end ih.2) ?_ e.2.2.2)⟩
        have hw := e.2.1
        rw [Set.mem_setOf_eq, he, Prod.eta]
        exact hw
    exact hAux _ h
  · rintro ⟨rfl, h⟩
    exact D.comp_map (B := D.withParameter) (t, ·) (fun _ h' => h') (fun _ _ _ _ e => ⟨rfl, e⟩) h

theorem thicken_withParameter_iff (D : BorelNear X) {A : Set (T × X)}
    {r : ℕ} {t : T} {x : X} :
    (t, x) ∈ D.withParameter.thicken A r ↔ x ∈ D.thicken {w | (t, w) ∈ A} r := by
  constructor
  · rintro ⟨⟨u, y⟩, hy, h, h'⟩
    change t = u at h
    subst u
    exact ⟨y, hy, h'⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨(t, y), hy, rfl, hxy⟩

theorem absorb_withParameter_iff (D : BorelNear X) {A B : Set (T × X)}
    {r : ℕ} {t : T} {x : X} :
    (t, x) ∈ D.withParameter.absorb r A B ↔
      x ∈ D.absorb r {w | (t, w) ∈ A} {w | (t, w) ∈ B} := by
  constructor
  · rintro (hx | ⟨⟨u, y⟩, hy, hxy⟩)
    · exact Or.inl hx
    · obtain ⟨rfl, hxy'⟩ := (D.comp_withParameter_iff).mp hxy
      exact Or.inr ⟨y, (D.thicken_withParameter_iff).mp hy, hxy'⟩
  · rintro (hx | ⟨y, hy, hxy⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨(t, y), (D.thicken_withParameter_iff).mpr hy,
        (D.comp_withParameter_iff).mpr ⟨rfl, hxy⟩⟩

end LocalHirschHyperfinite.BorelNear

namespace MetabelianHyperfinite.Cut

open Set LocalHirschHyperfinite

variable {X I : Type*} [MeasurableSpace X] [MeasurableEq X]

theorem measurableSet_wall_graph [MeasurableSpace (I → ℤ)] [MeasurableSingletonClass (I → ℤ)]
    [Countable (I → ℤ)] {D P : BorelNear X} {old Y : Set X} {a N p : ℕ}
    {coord : X → X → I → ℤ} (hOld : MeasurableSet old) (hY : MeasurableSet Y)
    (hCoord : Measurable fun q : X × X => coord q.1 q.2) (c : I → ℤ) :
    MeasurableSet {q : X × X | q.2 ∈ wall D P a N p old Y coord q.1 c} := by
  let A := D.withParameter.absorb a (Prod.snd ⁻¹' old)
    {q : X × X | q.2 ∈ patch P N p coord q.1 c}
  have hPatch : MeasurableSet {q : X × X | q.2 ∈ patch P N p coord q.1 c} :=
    (P.borel _).inter (hCoord (t := {w | InCube p 0 c w}) (Set.to_countable _).measurableSet)
  have hA : MeasurableSet A :=
    D.withParameter.measurableSet_absorb (hOld.preimage measurable_snd) hPatch
  have hA' (t : X) :
      {q : X | (t, q) ∈ A} = D.absorb a old (patch P N p coord t c) := by
    ext x
    exact D.absorb_withParameter_iff
  have he : {q : X × X | q.2 ∈ wall D P a N p old Y coord q.1 c} =
      (D.withParameter.thicken A a \ A) ∩ ({q : X × X | P.near (2 * N) q.1 q.2} ∩ Prod.snd ⁻¹' Y) := by
    ext q
    rcases q with ⟨t, x⟩
    have ht := D.thicken_withParameter_iff (A := A) (r := a) (t := t) (x := x)
    have hAa : (t,x) ∈ A ↔ x ∈ D.absorb a old (patch P N p coord t c) := by
      rw [← hA']
      rfl
    rw [hA'] at ht
    exact and_congr (and_congr ht.symm (not_congr hAa.symm)) Iff.rfl
  rw [he]
  exact ((D.withParameter.measurableSet_thicken hA a).diff hA).inter
    ((P.borel _).inter (hY.preimage measurable_snd))

variable {G : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableConstSMul G X]

/-- Centers in the same orbit can be enumerated from each point, giving a
Borel family even when there are uncountably many centers. -/
theorem exists_cellFamily_of_centered_sets [Countable I]
    (U : X → I → Set X) (B : Finset G)
    (hU : ∀ i, MeasurableSet {q : X × X | q.2 ∈ U q.1 i})
    (hCenter : ∀ ⦃x z i⦄, x ∈ U z i → moveRel (univ : Set G) x z)
    (hUnique : ∀ ⦃x z z' i i'⦄, x ∈ U z i → x ∈ U z' i' → z = z' ∧ i = i')
    (hMove : ∀ ⦃x y z i⦄, x ∈ U z i → y ∈ U z i → moveRel (B : Set G) x y) :
    ∃ F : CellFamily G X,
      (∀ x, x ∈ F.support ↔ ∃ z i, x ∈ U z i) ∧
      ∀ x y, F.rel x y ↔ ∃ z i, x ∈ U z i ∧ y ∈ U z i := by
  classical
  let dom : Set X := {x | ∃ z i, x ∈ U z i}
  let rel (x y : X) := ∃ z i, x ∈ U z i ∧ y ∈ U z i
  have hDom : MeasurableSet dom := by
    have he : dom = ⋃ (gi : G × I), {x | x ∈ U (gi.1 • x) gi.2} := by
      ext x
      change (∃ z i, x ∈ U z i) ↔ _
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, i, hx⟩
        obtain ⟨g, _, rfl⟩ := hCenter hx
        exact ⟨(g, i), hx⟩
      · rintro ⟨⟨g, i⟩, h⟩
        exact ⟨g • x, i, h⟩
    rw [he]
    exact MeasurableSet.iUnion fun gi =>
      (hU gi.2).preimage ((measurable_const_smul gi.1).prodMk measurable_id)
  have hRel : BorelRel rel := by
    have he : {q : X × X | rel q.1 q.2} = ⋃ gi : G × I,
        {q : X × X | q.1 ∈ U (gi.1 • q.1) gi.2 ∧ q.2 ∈ U (gi.1 • q.1) gi.2} := by
      ext q
      change (∃ z i, q.1 ∈ U z i ∧ q.2 ∈ U z i) ↔ _
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, i, hx, hy⟩
        obtain ⟨g, _, rfl⟩ := hCenter hx
        exact ⟨(g, i), hx, hy⟩
      · rintro ⟨⟨g, i⟩, hx, hy⟩
        exact ⟨g • q.1, i, hx, hy⟩
    change MeasurableSet {q : X × X | rel q.1 q.2}
    rw [he]
    apply MeasurableSet.iUnion
    intro gi
    have hf : Measurable (fun q : X × X => gi.1 • q.1) :=
      (measurable_const_smul gi.1).comp measurable_fst
    exact ((hU gi.2).preimage (hf.prodMk measurable_fst)).inter
      ((hU gi.2).preimage (hf.prodMk measurable_snd))
  let F : CellFamily G X := {
    support := dom
    rel := rel
    measurable_support := hDom
    measurable_rel := hRel
    endpoints_mem := by rintro x y ⟨z, i, hx, hy⟩; exact ⟨⟨z, i, hx⟩, ⟨z, i, hy⟩⟩
    refl := by rintro x ⟨z, i, h⟩; exact ⟨z, i, h, h⟩
    symm := by rintro x y ⟨z, i, hx, hy⟩; exact ⟨z, i, hy, hx⟩
    trans := by
      rintro x y w ⟨z, i, hx, hy⟩ ⟨z', i', hy', hw⟩
      obtain ⟨rfl, rfl⟩ := hUnique hy hy'
      exact ⟨z, i, hx, hw⟩
    finite_class := by
      intro x
      refine ((B.image (· • x)).finite_toSet).subset ?_
      rintro y ⟨z, i, hx, hy⟩
      obtain ⟨g, hg, rfl⟩ := hMove hx hy
      exact Finset.mem_image_of_mem _ hg
    within_orbit := by
      rintro x y ⟨z, i, hx, hy⟩
      obtain ⟨g, _, he⟩ := hMove hx hy
      exact ⟨g, mem_univ _, he⟩ }
  exact ⟨F, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end MetabelianHyperfinite.Cut
