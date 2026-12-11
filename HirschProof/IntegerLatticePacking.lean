import HirschProof.ClopenPacking
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
noncomputable section

open Set Topology TopologicalSpace
open scoped Pointwise

namespace LocalHirschHyperfinite

/-- Each finite test set is in the image of a lattice of fixed rank. -/
def HasBoundedIntegerLifts (G : Type*) [Group G] (e : ℕ) : Prop :=
  ∀ K : Finset G, ∃ f : Multiplicative (Fin e → ℤ) →* G,
    ∀ g ∈ K, g ∈ Set.range f

private def intBox (e : ℕ) (s : ℤ) : Finset (Fin e → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(s : ℤ)) s)

private theorem mem_intBox {e : ℕ} {s : ℤ} {v : Fin e → ℤ} :
    v ∈ intBox e s ↔ ∀ i, -s ≤ v i ∧ v i ≤ s := by
  simp only [intBox,Fintype.mem_piFinset,Finset.mem_Icc]

section Packing
attribute [local instance] Classical.decEq

variable {G : Type*} [Group G]

private def latticeImage {e : ℕ} (f : Multiplicative (Fin e → ℤ) →* G) (s : ℤ) : Finset G := by
  classical
  exact (intBox e s).image (fun v => f (Multiplicative.ofAdd v))

private theorem mem_latticeImage {e : ℕ} {f : Multiplicative (Fin e → ℤ) →* G} {s : ℤ} {g : G} :
    g ∈ latticeImage f s ↔ ∃ v : Fin e → ℤ, (∀ i, -s ≤ v i ∧ v i ≤ s) ∧
      f (Multiplicative.ofAdd v) = g := by
  classical
  simp only [latticeImage,Finset.mem_image,mem_intBox]

private theorem exists_latticeImage_bound {e : ℕ} {f : Multiplicative (Fin e → ℤ) →* G}
    {K : Finset G} (hK : ∀ g ∈ K, g ∈ Set.range f) :
    ∃ n : ℕ, K ⊆ latticeImage f n := by
  classical
  have hex (g : G) : ∃ v : Fin e → ℤ, g ∈ K → f (Multiplicative.ofAdd v) = g := by
    by_cases hg : g ∈ K
    · obtain ⟨v,he⟩ := hK g hg
      exact ⟨Multiplicative.toAdd v,fun _ => he⟩
    · exact ⟨0,fun h => (hg h).elim⟩
  choose v hv using hex
  let R (g : G) := (Finset.univ : Finset (Fin e)).sup (fun i => (v g i).natAbs)
  refine ⟨K.sup R, fun g hg => mem_latticeImage.mpr ⟨v g,?_,hv g hg⟩⟩
  intro i
  have h : (v g i).natAbs ≤ K.sup R :=
    (Finset.le_sup (f := fun i => (v g i).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := R) hg)
  have h' := Int.ofNat_le.mpr h
  omega

private theorem inv_mem_latticeImage {e : ℕ} (f : Multiplicative (Fin e → ℤ) →* G) (s : ℤ) :
    SymmetricMoves (latticeImage f s) := by
  intro g hg
  obtain ⟨v,hv,rfl⟩ := mem_latticeImage.mp hg
  refine mem_latticeImage.mpr ⟨-v,fun i => ?_,?_⟩
  · obtain ⟨ha,hb⟩ := hv i
    change -s ≤ -(v i) ∧ -(v i) ≤ s
    omega
  · exact f.map_inv (Multiplicative.ofAdd v)

private theorem triple_latticeImage {e : ℕ} (f : Multiplicative (Fin e → ℤ) →* G) (s : ℤ) :
    latticeImage f s * latticeImage f s * latticeImage f s ⊆ latticeImage f (3*s) := by
  classical
  intro g hg
  obtain ⟨d,hd,c,hc,rfl⟩ := Finset.mem_mul.mp hg
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hd
  obtain ⟨v,hv,rfl⟩ := mem_latticeImage.mp ha
  obtain ⟨w,hw,rfl⟩ := mem_latticeImage.mp hb
  obtain ⟨q,hq,rfl⟩ := mem_latticeImage.mp hc
  refine mem_latticeImage.mpr ⟨v+w+q,fun i => ?_,?_⟩
  · have h₁ := hv i
    have h₂ := hw i
    have h₃ := hq i
    change -(3*s) ≤ v i + w i + q i ∧ v i + w i + q i ≤ 3*s
    omega
  · change f (Multiplicative.ofAdd v * Multiplicative.ofAdd w * Multiplicative.ofAdd q) = _
    rw [map_mul,map_mul]

private def boxCode {e : ℕ} (s : ℕ) (v : Fin e → ℤ) : Fin e → ℤ :=
  fun i => (v i + 3*(s : ℤ)) / ((s : ℤ)+1)

private theorem boxCode_mem {e s : ℕ} {v : Fin e → ℤ}
    (h : ∀ i, -(3*(s : ℤ)) ≤ v i ∧ v i ≤ 3*(s : ℤ)) (i : Fin e) :
    boxCode s v i ∈ Finset.Icc (0 : ℤ) 5 := by
  have hdiv : 0 < (s : ℤ)+1 := by omega
  have hne : 0 ≤ v i + 3*(s : ℤ) := by have := (h i).1; omega
  have hlt : v i + 3*(s : ℤ) < 6*((s : ℤ)+1) := by have := (h i).2; omega
  refine Finset.mem_Icc.mpr ⟨Int.ediv_nonneg hne (le_of_lt hdiv),?_⟩
  have h6 := (Int.ediv_lt_iff_lt_mul hdiv).mpr hlt
  change (v i + 3*(s : ℤ)) / ((s : ℤ)+1) ≤ 5
  omega

private theorem boxCode_eq_imp {e s : ℕ} {v w : Fin e → ℤ}
    (h : boxCode s v = boxCode s w) :
    ∀ i, -(s : ℤ) ≤ v i - w i ∧ v i - w i ≤ s := by
  intro i
  have hdiv : 0 < (s : ℤ)+1 := by omega
  let a := v i + 3*(s : ℤ)
  let b := w i + 3*(s : ℤ)
  let m := (s : ℤ)+1
  have hab : a/m = b/m := congrFun h i
  have ha := Int.emod_add_mul_ediv a m
  have hb := Int.emod_add_mul_ediv b m
  have hra : a % m ≤ (s : ℤ) := by
    have hz : a % m < (s : ℤ)+1 := Int.emod_lt_of_pos a hdiv
    omega
  have hrb : b % m ≤ (s : ℤ) := by
    have hz : b % m < (s : ℤ)+1 := Int.emod_lt_of_pos b hdiv
    omega
  have hma : 0 ≤ a % m := Int.emod_nonneg a hdiv.ne.symm
  have hmb : 0 ≤ b % m := Int.emod_nonneg b hdiv.ne.symm
  rw [hab] at ha
  have hdiff : v i - w i = a % m - b % m := by
    have he : a-b = a % m - b % m := by omega
    change a-b = a % m - b % m at he
    simp only [a,b] at he
    omega
  exact ⟨by linarith,by linarith⟩

/-- A fixed number of integer generators gives uniform cubic packing. The lattice
maps may have a kernel, so finite torsion in the image poses no problem. -/
theorem uniformCubicPacking_of_integerLifts (e : ℕ) (h : HasBoundedIntegerLifts G e) :
    UniformCubicPacking G (6^e) := by
  classical
  intro K
  obtain ⟨f,hf⟩ := h K
  obtain ⟨s,hs⟩ := exists_latticeImage_bound hf
  let B := latticeImage f (s : ℤ)
  refine ⟨B,hs,mem_latticeImage.mpr ⟨0,fun i => by simp, f.map_one⟩,
    inv_mem_latticeImage f s,?_⟩
  intro T hT hSep
  have hlift (g : G) : ∃ v : Fin e → ℤ, g ∈ T →
      (∀ i, -(3*(s : ℤ)) ≤ v i ∧ v i ≤ 3*(s : ℤ)) ∧ f (Multiplicative.ofAdd v) = g := by
    by_cases hg : g ∈ T
    · obtain ⟨v,hv,he⟩ := mem_latticeImage.mp (triple_latticeImage f s (hT hg))
      exact ⟨v,fun _ => ⟨hv,he⟩⟩
    · exact ⟨0,fun hc => (hg hc).elim⟩
  choose v hv using hlift
  let D := Fintype.piFinset (fun _ : Fin e => Finset.Icc (0 : ℤ) 5)
  have hmap : Set.MapsTo (fun g => boxCode s (v g)) (↑T : Set G) (↑D : Set (Fin e → ℤ)) :=
    fun g hg => Fintype.mem_piFinset.mpr fun i => boxCode_mem (hv g hg).1 i
  have hinj : Set.InjOn (fun g => boxCode s (v g)) (↑T : Set G) := by
    intro g hg k hk he
    by_contra hn
    apply hSep g hg k hk hn
    refine mem_latticeImage.mpr ⟨v g-v k,boxCode_eq_imp he,?_⟩
    change f (Multiplicative.ofAdd (v g) * (Multiplicative.ofAdd (v k))⁻¹) = _
    rw [map_mul,map_inv,(hv g hg).2,(hv k hk).2]
  have hcard : D.card = 6^e := by
    simp [D,Fintype.card_piFinset]
  exact hcard ▸ Finset.card_le_card_of_injOn _ hmap hinj

end Packing

universe u

theorem compactClopenDADLE_of_integerLifts {G : Type u} [Group G]
    {e : ℕ} (h : HasBoundedIntegerLifts G e) : CompactClopenDADLE G (6^e) :=
  compactClopenDADLE_of_cubicPacking (uniformCubicPacking_of_integerLifts e h)

end LocalHirschHyperfinite
