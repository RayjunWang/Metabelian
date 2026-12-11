import Definitions.Def_MetabelianCovers
import Definitions.Def_HellmanLevy_CBER_IsBorelRel
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set

abbrev BorelRel {X : Type*} [MeasurableSpace X] (R : X → X → Prop) :=
  HellmanLevy.CBER.IsBorelRel R

def RelImage {X : Type*} (R : X → X → Prop) (U : Set X) : Set X :=
  {x | ∃ y ∈ U, R y x}

/-- Composition in the order in which the moves are made. -/
def RelComp {X : Type*} (R S : X → X → Prop) (x z : X) : Prop :=
  ∃ y, R x y ∧ S y z

def RelPow {X : Type*} (R : X → X → Prop) : ℕ → X → X → Prop
  | 0 => Eq
  | n + 1 => RelComp (RelPow R n) R

def restrictRel {X : Type*} (U : Set X) (R : X → X → Prop) (x y : X) : Prop :=
  x ∈ U ∧ y ∈ U ∧ R x y

section Action

variable {G X : Type*} [Group G] [MulAction G X]

theorem orbitRel_iff_move (x y : X) :
    (MulAction.orbitRel G X).r x y ↔ moveRel (Set.univ : Set G) x y := by
  change (∃ g : G, g • y = x) ↔ _
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g⁻¹, mem_univ _, inv_smul_smul g y⟩
  · rintro ⟨g, _, rfl⟩
    exact ⟨g⁻¹, inv_smul_smul g x⟩

theorem moveRel_subset {C D : Set G} (h : C ⊆ D) :
    moveRel (X := X) C ≤ moveRel D := by
  rintro x y ⟨g, hg, rfl⟩
  exact ⟨g, h hg, rfl⟩

theorem RelComp.withinOrbit {R S : X → X → Prop}
    (hR : R ≤ (MulAction.orbitRel G X).r) (hS : S ≤ (MulAction.orbitRel G X).r) :
    RelComp R S ≤ (MulAction.orbitRel G X).r := by
  rintro x z ⟨y, hxy, hyz⟩
  exact (MulAction.orbitRel G X).iseqv.trans (hR x y hxy) (hS y z hyz)

theorem CellFamily.withinOrbit [MeasurableSpace X] (F : CellFamily G X) :
    F.rel ≤ (MulAction.orbitRel G X).r :=
  fun x y h => (orbitRel_iff_move x y).2 (F.within_orbit h)

variable [MeasurableSpace X] [MeasurableConstSMul G X] [Countable G]

theorem measurableSet_relImage {R : X → X → Prop} (hR : BorelRel R)
    (hOrbit : R ≤ (MulAction.orbitRel G X).r) {U : Set X} (hU : MeasurableSet U) :
    MeasurableSet (RelImage R U) := by
  have he : RelImage R U = ⋃ g : G, {x | g • x ∈ U ∧ R (g • x) x} := by
    ext x
    simp only [RelImage, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hRxy⟩
      obtain ⟨g, hg⟩ := hOrbit y x hRxy
      change g • x = y at hg
      exact ⟨g, by simpa only [hg] using hy, by simpa only [hg] using hRxy⟩
    · rintro ⟨g, hg, hrg⟩
      exact ⟨g • x, hg, hrg⟩
  rw [he]
  exact MeasurableSet.iUnion fun g => (hU.preimage (measurable_const_smul g)).inter
    (hR.preimage ((measurable_const_smul g).prodMk measurable_id))

theorem BorelRel.comp {R S : X → X → Prop} (hR : BorelRel R) (hS : BorelRel S)
    (hOrbit : R ≤ (MulAction.orbitRel G X).r) : BorelRel (RelComp R S) := by
  have he : {p : X × X | RelComp R S p.1 p.2} =
      ⋃ g : G, {p : X × X | R p.1 (g • p.1) ∧ S (g • p.1) p.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, RelComp]
    constructor
    · rintro ⟨y, hxy, hyz⟩
      obtain ⟨g, _, rfl⟩ := (orbitRel_iff_move p.1 y).1 (hOrbit p.1 y hxy)
      exact ⟨g, hxy, hyz⟩
    · rintro ⟨g, hxy, hyz⟩
      exact ⟨g • p.1, hxy, hyz⟩
  change MeasurableSet {p : X × X | RelComp R S p.1 p.2}
  rw [he]
  apply MeasurableSet.iUnion
  intro g
  have hg : Measurable (fun p : X × X => g • p.1) :=
    (measurable_const_smul g).comp measurable_fst
  exact (hR.preimage (measurable_fst.prodMk hg)).inter
    (hS.preimage (hg.prodMk measurable_snd))

variable [MeasurableEq X]

theorem moveRel_measurable (C : Set G) : BorelRel (moveRel (X := X) C) := by
  have he : {p : X × X | moveRel C p.1 p.2} =
      ⋃ g : C, {p : X × X | (g : G) • p.1 = p.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, moveRel]
    exact ⟨fun ⟨g, hg, hgp⟩ => ⟨⟨g, hg⟩, hgp⟩, fun ⟨g, hgp⟩ => ⟨g, g.property, hgp⟩⟩
  change MeasurableSet {p : X × X | moveRel C p.1 p.2}
  rw [he]
  exact MeasurableSet.iUnion fun g => measurableSet_eq_fun
    ((measurable_const_smul (g : G)).comp measurable_fst) measurable_snd

theorem orbitRel_borel : BorelRel (MulAction.orbitRel G X).r := by
  have he : (MulAction.orbitRel G X).r = moveRel (Set.univ : Set G) :=
    funext fun x => funext fun y => propext (orbitRel_iff_move x y)
  rw [he]
  exact moveRel_measurable _

theorem RelPow.borel {R : X → X → Prop} (hR : BorelRel R)
    (hOrbit : R ≤ (MulAction.orbitRel G X).r) (n : ℕ) :
    BorelRel (RelPow R n) ∧ RelPow R n ≤ (MulAction.orbitRel G X).r := by
  induction n with
  | zero =>
    exact ⟨measurableSet_eq_fun measurable_fst measurable_snd,
      fun x y h => h ▸ (MulAction.orbitRel G X).iseqv.refl x⟩
  | succ n ih =>
    exact ⟨ih.1.comp hR ih.2, RelComp.withinOrbit ih.2 hOrbit⟩

end Action

section Measurable

variable {X : Type*} [MeasurableSpace X]

theorem BorelRel.restrict {R : X → X → Prop} (hR : BorelRel R)
    {U : Set X} (hU : MeasurableSet U) : BorelRel (restrictRel U R) :=
  (hU.preimage measurable_fst).inter ((hU.preimage measurable_snd).inter hR)

theorem BorelRel.inv {R : X → X → Prop} (hR : BorelRel R) :
    BorelRel (fun x y => R y x) :=
  hR.preimage (measurable_snd.prodMk measurable_fst)

theorem BorelRel.or {R S : X → X → Prop} (hR : BorelRel R) (hS : BorelRel S) :
    BorelRel (fun x y => R x y ∨ S x y) := hR.union hS

theorem BorelRel.and {R S : X → X → Prop} (hR : BorelRel R) (hS : BorelRel S) :
    BorelRel (fun x y => R x y ∧ S x y) := hR.inter hS

theorem BorelRel.iUnion {I : Type*} [Countable I] {R : I → X → X → Prop}
    (hR : ∀ i, BorelRel (R i)) : BorelRel (fun x y => ∃ i, R i x y) := by
  change MeasurableSet {p : X × X | ∃ i, R i p.1 p.2}
  have he : {p : X × X | ∃ i, R i p.1 p.2} = ⋃ i, {p : X × X | R i p.1 p.2} := by
    ext p
    simp
  rw [he]
  exact MeasurableSet.iUnion hR

theorem BorelRel.iInter {I : Type*} [Countable I] {R : I → X → X → Prop}
    (hR : ∀ i, BorelRel (R i)) : BorelRel (fun x y => ∀ i, R i x y) := by
  change MeasurableSet {p : X × X | ∀ i, R i p.1 p.2}
  have he : {p : X × X | ∀ i, R i p.1 p.2} = ⋂ i, {p : X × X | R i p.1 p.2} := by
    ext p
    simp
  rw [he]
  exact MeasurableSet.iInter hR

end Measurable

end MetabelianHyperfinite
