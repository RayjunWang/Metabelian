import Definitions.Def_LocalHirsch20261125
import HirschProof.WeightedStages

set_option autoImplicit false
noncomputable section

namespace LocalHirschHyperfinite

open Set

/-- Closed integer balls for a left-invariant proper length on a countable group. -/
structure ProperGroupBalls (G : Type*) [Group G] where
  ball : ℕ → Finset G
  one_mem : ∀ r, 1 ∈ ball r
  inv_mem : ∀ {r g}, g ∈ ball r → g⁻¹ ∈ ball r
  mul_mem : ∀ {r s g h}, g ∈ ball r → h ∈ ball s → h*g ∈ ball (r+s)
  mono : Monotone ball
  zero : ∀ {g}, g ∈ ball 0 → g = 1
  exhaustive : ∀ g, ∃ r, g ∈ ball r

namespace ProperGroupBalls

variable {G : Type*} [Group G]

theorem finite_subset (B : ProperGroupBalls G) (F : Finset G) :
    ∃ r, ∀ g ∈ F, g ∈ B.ball r := by
  classical
  choose r hr using B.exhaustive
  exact ⟨F.sup r, fun g hg => B.mono (Finset.le_sup hg) (hr g)⟩

/-- The enumerated letter with index `i` and its inverse both cost `i+1`. -/
private def weightedStep (e : ℕ → G) (a : ℕ) (x y : G) : Prop :=
  ∃ i, a = i+1 ∧ (e i*x = y ∨ (e i)⁻¹*x = y)

private theorem weightedStep_symm (e : ℕ → G) :
    ∀ a x y, weightedStep e a x y → weightedStep e a y x := by
  rintro a x y ⟨i,hi,hxy | hxy⟩
  · exact ⟨i,hi,Or.inr (by rw [← hxy, inv_mul_cancel_left])⟩
  · exact ⟨i,hi,Or.inl (by rw [← hxy, mul_inv_cancel_left])⟩

private theorem weightedWalk_right_mul (e : ℕ → G) {x y : G} {a : ℕ}
    (h : CostWalk (weightedStep e) x y a) (z : G) :
    CostWalk (weightedStep e) (x*z) (y*z) a := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih =>
    obtain ⟨i,hi,hxy | hxy⟩ := h
    · exact .cons ⟨i,hi,Or.inl (by rw [← mul_assoc, hxy])⟩ ih
    · exact .cons ⟨i,hi,Or.inr (by rw [← mul_assoc, hxy])⟩ ih

private theorem weightedWalk_finiteBound [DecidableEq G] (e : ℕ → G) {r a : ℕ} {x y : G}
    (h : CostWalk (weightedStep e) x y a) (har : a ≤ r) :
    ∃ g ∈ wordBall (((Finset.range r).image e) ∪ ((Finset.range r).image fun i => (e i)⁻¹)) a,
      g*x = y := by
  classical
  let A := ((Finset.range r).image e) ∪ ((Finset.range r).image fun i => (e i)⁻¹)
  change ∃ g ∈ wordBall A a, g*x = y
  induction h with
  | nil => exact ⟨1,one_mem_wordBall A 0,one_mul _⟩
  | @cons x y z a b hs _ ih =>
    obtain ⟨k,hk,hkz⟩ := ih (by omega)
    obtain ⟨i,hi,his | his⟩ := hs
    · have hm : e i ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      exact ⟨k*e i,wordBall_mono A (by omega) (wordBall_append_mem A hk hm),
        by rw [mul_assoc,his,hkz]⟩
    · have hm : (e i)⁻¹ ∈ A := Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun j => (e j)⁻¹) (Finset.mem_range.mpr (by omega)))
      exact ⟨k*(e i)⁻¹,wordBall_mono A (by omega) (wordBall_append_mem A hk hm),
        by rw [mul_assoc,his,hkz]⟩

private def WeightedBall (e : ℕ → G) (r : ℕ) : Set G :=
  {g | ∃ a ≤ r, CostWalk (weightedStep e) 1 g a}

private theorem finite_weightedBall (e : ℕ → G) (r : ℕ) : (WeightedBall e r).Finite := by
  classical
  let A := ((Finset.range r).image e) ∪ ((Finset.range r).image fun i => (e i)⁻¹)
  apply (wordBall A r).finite_toSet.subset
  rintro g ⟨a,ha,h⟩
  obtain ⟨k,hk,he⟩ := weightedWalk_finiteBound e h ha
  have hkg : k = g := by simpa only [mul_one] using he
  subst k
  exact wordBall_mono A ha hk

/-- A chosen enumeration yields integer balls containing every group element at a finite radius. -/
def ofEnumeration (e : ℕ → G) (he : Function.Surjective e) : ProperGroupBalls G := by
  let B (n : ℕ) := (finite_weightedBall e n).toFinset
  have hB (n : ℕ) (g : G) : g ∈ B n ↔ ∃ a ≤ n, CostWalk (weightedStep e) 1 g a :=
    Set.Finite.mem_toFinset _
  refine {
    ball := B
    one_mem := fun r => (hB r 1).mpr ⟨0,Nat.zero_le r,.nil _⟩
    inv_mem := ?_
    mul_mem := ?_
    mono := ?_
    zero := ?_
    exhaustive := ?_ }
  · intro r g hg
    obtain ⟨a,ha,p⟩ := (hB r g).mp hg
    refine (hB r g⁻¹).mpr ⟨a,ha,?_⟩
    simpa only [mul_inv_cancel,one_mul] using weightedWalk_right_mul e (p.reverse (weightedStep_symm e)) g⁻¹
  · intro r s g h hg hh
    obtain ⟨a,ha,p⟩ := (hB r g).mp hg
    obtain ⟨b,hb,q⟩ := (hB s h).mp hh
    refine (hB _ _).mpr ⟨a+b,Nat.add_le_add ha hb,p.append ?_⟩
    simpa only [one_mul] using weightedWalk_right_mul e q g
  · intro r s hrs g hg
    obtain ⟨a,ha,h⟩ := (hB r g).mp hg
    exact (hB s g).mpr ⟨a,ha.trans hrs,h⟩
  · intro g hg
    obtain ⟨a,ha,p⟩ := (hB 0 g).mp hg
    exact (p.zero_eq (by rintro t x y ⟨i,hi,_⟩; omega) (by omega)).symm
  · intro g
    obtain ⟨i,rfl⟩ := he g
    refine ⟨i+1,(hB _ _).mpr ⟨i+1,le_rfl,CostWalk.single ?_⟩⟩
    exact ⟨i,rfl,Or.inl (mul_one _)⟩

def ofCountable (G : Type*) [Group G] [Countable G] : ProperGroupBalls G :=
  ofEnumeration (Classical.choose (exists_surjective_nat G))
    (Classical.choose_spec (exists_surjective_nat G))

variable {X : Type*} [MulAction G X] [MeasurableSpace X] [MeasurableEq X] [Countable G]

/-- A proper length induces uniformly finite Borel orbit balls for any Borel action. -/
def toBorelNear (B : ProperGroupBalls G) (hact : BorelAction G X) : BorelNear X := by
  classical
  let e := Classical.choose (exists_surjective_nat G)
  have he := Classical.choose_spec (exists_surjective_nat G)
  refine {
    near := fun r x y => ∃ g ∈ B.ball r, g • x = y
    refl := fun r x => ⟨1,B.one_mem r,one_smul _ _⟩
    symm := ?_
    mono := by
      rintro r s hrs x y ⟨g,hg,hxy⟩
      exact ⟨g,B.mono hrs hg,hxy⟩
    triangle := ?_
    zero := ?_
    borel := ?_
    moves := fun i x => e i • x
    measurable_moves := fun i => hact (e i)
    moves_cover := ?_
    uniformly_finite := ?_ }
  · rintro r x y ⟨g,hg,rfl⟩
    exact ⟨g⁻¹,B.inv_mem hg,inv_smul_smul _ _⟩
  · rintro r s x y z ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
    exact ⟨h*g,B.mul_mem hg hh,mul_smul _ _ _⟩
  · rintro x y ⟨g,hg,rfl⟩
    rw [B.zero hg, one_smul]
  · intro r
    have heq : {p : X×X | ∃ g ∈ B.ball r, g • p.1 = p.2} =
        ⋃ g : (B.ball r : Set G), {p : X×X | g.val • p.1 = p.2} := by
      ext p
      simp only [mem_setOf_eq,mem_iUnion]
      exact ⟨fun ⟨g,hg,h⟩ => ⟨⟨g,hg⟩,h⟩,fun ⟨g,h⟩ => ⟨g,g.property,h⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun g => measurableSet_eq_fun
      ((hact g.val).comp measurable_fst) measurable_snd
  · rintro r x y ⟨g,_,hxy⟩
    obtain ⟨i,hig⟩ := he g
    refine ⟨i,?_⟩
    change e i • x = y
    change e i = g at hig
    rw [hig,hxy]
  · refine fun r => ⟨(B.ball r).card,fun x => ⟨(B.ball r).image (fun g => g • x),
      Finset.card_image_le,?_⟩⟩
    rintro y ⟨g,hg,rfl⟩
    exact Finset.mem_image_of_mem _ hg

theorem toBorelNear_iff (B : ProperGroupBalls G) (hact : BorelAction G X) (r : ℕ) (x y : X) :
    (B.toBorelNear hact).near r x y ↔ ∃ g ∈ B.ball r, g • x = y := Iff.rfl

theorem near_smul (B : ProperGroupBalls G) (hact : BorelAction G X)
    {r : ℕ} {g : G} (hg : g ∈ B.ball r) (x : X) :
    (B.toBorelNear hact).near r x (g • x) := ⟨g,hg,rfl⟩

theorem toBorelNear_iff_orbit (B : ProperGroupBalls G) (hact : BorelAction G X) (x y : X) :
    (∃ r, (B.toBorelNear hact).near r x y) ↔ orbitRel G x y := by
  constructor
  · rintro ⟨r,g,_,he⟩
    exact ⟨g,he⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨r,hg⟩ := B.exhaustive g
    exact ⟨r,B.near_smul hact hg x⟩

theorem wordNear_controlled (B : ProperGroupBalls G) (A : Finset G) (hA : SymmetricMoves A)
    (hact : BorelAction G X) (r : ℕ) : ∃ s, ∀ ⦃x y : X⦄,
    (wordNear A hA hact).near r x y → (B.toBorelNear hact).near s x y := by
  obtain ⟨s,hs⟩ := B.finite_subset (wordBall A r)
  refine ⟨s,?_⟩
  rintro x y ⟨a,ha,p⟩
  obtain ⟨g,hg,rfl⟩ := p.exists_wordBall A (by rintro t u v ⟨rfl,d,hd,he⟩; exact ⟨by omega,d,hd,he⟩)
  exact B.near_smul hact (hs g (wordBall_mono A ha hg)) x

theorem wordNear_smul_bounded (A : Finset G) (hA : SymmetricMoves A)
    (hgen : Subgroup.closure (A : Set G) = ⊤) (hact : BorelAction G X) (g : G) :
    ∃ r, ∀ x : X, (wordNear A hA hact).near r x (g • x) := by
  let D := wordNear A hA hact
  have hg : g ∈ Subgroup.closure (A : Set G) := hgen.symm ▸ (Subgroup.mem_top g)
  apply Subgroup.closure_induction (p := fun g _ => ∃ r, ∀ x : X, D.near r x (g • x)) _ _ _ _ hg
  · exact fun a ha => ⟨1, wordNear_generator A hA hact ha⟩
  · exact ⟨0,fun x => by simpa only [one_smul] using D.refl 0 x⟩
  · rintro g h _ _ ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨s+r,fun x => by simpa only [mul_smul] using D.triangle (hs x) (hr (h • x))⟩
  · rintro g _ ⟨r,hr⟩
    exact ⟨r,fun x => by simpa only [smul_inv_smul] using D.symm r (hr (g⁻¹ • x))⟩

theorem controlled_by_wordNear (B : ProperGroupBalls G) (A : Finset G) (hA : SymmetricMoves A)
    (hgen : Subgroup.closure (A : Set G) = ⊤) (hact : BorelAction G X) (r : ℕ) : ∃ s, ∀ ⦃x y : X⦄,
    (B.toBorelNear hact).near r x y → (wordNear A hA hact).near s x y := by
  classical
  choose k hk using wordNear_smul_bounded A hA hgen hact
  refine ⟨(B.ball r).sup k,?_⟩
  rintro x y ⟨g,hg,rfl⟩
  exact (wordNear A hA hact).mono (Finset.le_sup hg) (hk g x)

end ProperGroupBalls

variable {X : Type*} [MeasurableSpace X]

theorem asdim_of_two_near_comparisons (D B : BorelNear X) {A : Set X} {d : ℕ}
    (hDB : ∀ r : ℕ, ∃ s : ℕ, ∀ ⦃x y⦄, D.near r x y → B.near s x y)
    (hBD : ∀ s : ℕ, ∃ r : ℕ, ∀ ⦃x y⦄, B.near s x y → D.near r x y)
    (hA : BorelAsdimLE B d A) : BorelAsdimLE D d A := by
  intro r
  obtain ⟨s,hs⟩ := hDB r
  obtain ⟨U,R,hUA,hUm,hUcov,hUbound⟩ := hA s
  obtain ⟨R',hR'⟩ := hBD R
  refine ⟨U,R',hUA,hUm,hUcov,fun i x y hxy => ?_⟩
  exact hR' (hUbound i (D.comp_mono_near B (fun _ _ _ _ h => hs h) hxy))

theorem coreExhaustion_of_two_near_comparisons (D B : BorelNear X)
    (hDB : ∀ r : ℕ, ∃ s : ℕ, ∀ ⦃x y⦄, D.near r x y → B.near s x y)
    (hBD : ∀ s : ℕ, ∃ r : ℕ, ∀ ⦃x y⦄, B.near s x y → D.near r x y)
    (hB : HasCoreExhaustion B) : HasCoreExhaustion D := by
  obtain ⟨d,K,hKm,hK,hKcov,hKd⟩ := hB
  exact ⟨d,K,hKm,hK,hKcov,fun j => asdim_of_two_near_comparisons D B hDB hBD (hKd j)⟩

end LocalHirschHyperfinite
