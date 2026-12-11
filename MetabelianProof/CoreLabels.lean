import MetabelianProof.CoreRelations

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
  {L : ProperIntegerLength G} {h h' : X → ℕ} {C D : Set G} {R S : X → X → Prop}

/-- The height changes by at most twice the length of the acting element. -/
def HeightRegular (L : ProperIntegerLength G) (h : X → ℕ) : Prop :=
  ∀ (g : G) (x : X), h (g • x) ≤ h x + 2 * L.len g

namespace HasBoundedLabels

theorem mono_labels (hR : HasBoundedLabels L h C R) (hCD : C ⊆ D) :
    HasBoundedLabels L h D R := by
  obtain ⟨b,hb,hR⟩ := hR
  refine ⟨b,hb,fun x y hxy => ?_⟩
  obtain ⟨⟨g,hg,he,hℓ⟩,⟨k,hk,he',hℓ'⟩⟩ := hR hxy
  exact ⟨⟨g,hCD hg,he,hℓ⟩,⟨k,hCD hk,he',hℓ'⟩⟩

theorem mono_rel (hR : HasBoundedLabels L h C R) (hSR : S ≤ R) :
    HasBoundedLabels L h C S := by
  obtain ⟨b,hb,hR⟩ := hR
  exact ⟨b,hb,fun x y hxy => hR (hSR x y hxy)⟩

theorem mono_height (hR : HasBoundedLabels L h C R) (hh : h ≤ h') :
    HasBoundedLabels L h' C R := by
  obtain ⟨b,hb,hR⟩ := hR
  refine ⟨b,hb,fun x y hxy => ?_⟩
  obtain ⟨⟨g,hg,he,hℓ⟩,⟨k,hk,he',hℓ'⟩⟩ := hR hxy
  exact ⟨⟨g,hg,he,hℓ.trans (hb (hh x))⟩,⟨k,hk,he',hℓ'.trans (hb (hh y))⟩⟩

theorem inv (hR : HasBoundedLabels L h C R) :
    HasBoundedLabels L h C (fun x y => R y x) := by
  obtain ⟨b,hb,hR⟩ := hR
  exact ⟨b,hb,fun _ _ hxy => (hR hxy).symm⟩

theorem union (hR : HasBoundedLabels L h C R) (hS : HasBoundedLabels L h D S) :
    HasBoundedLabels L h (C ∪ D) (fun x y => R x y ∨ S x y) := by
  obtain ⟨b,hb,hR⟩ := hR
  obtain ⟨c,hc,hS⟩ := hS
  refine ⟨fun t => max (b t) (c t),fun s t hst => max_le_max (hb hst) (hc hst),?_⟩
  intro x y hxy
  rcases hxy with hxy | hxy
  · obtain ⟨⟨g,hg,he,hℓ⟩,⟨k,hk,he',hℓ'⟩⟩ := hR hxy
    exact ⟨⟨g,Or.inl hg,he,hℓ.trans (le_max_left _ _)⟩,
      ⟨k,Or.inl hk,he',hℓ'.trans (le_max_left _ _)⟩⟩
  · obtain ⟨⟨g,hg,he,hℓ⟩,⟨k,hk,he',hℓ'⟩⟩ := hS hxy
    exact ⟨⟨g,Or.inr hg,he,hℓ.trans (le_max_right _ _)⟩,
      ⟨k,Or.inr hk,he',hℓ'.trans (le_max_right _ _)⟩⟩

theorem iUnion_finset {I : Type*} (K : Finset I) (A : I → Set G) (T : I → X → X → Prop)
    (hT : ∀ i ∈ K, HasBoundedLabels L h (A i) (T i)) :
    HasBoundedLabels L h (⋃ i ∈ K, A i) (fun x y => ∃ i ∈ K, T i x y) := by
  classical
  choose b hb using fun i : K => hT i i.property
  let B (t : ℕ) := K.attach.sup (fun i => b i t)
  have hdom (i : K) (t : ℕ) : b i t ≤ B t :=
    Finset.le_sup (s := K.attach) (f := fun j => b j t) (Finset.mem_attach K i)
  refine ⟨B,fun _ _ hst => Finset.sup_mono_fun fun i _ => (hb i).1 hst,?_⟩
  rintro x y ⟨i,hi,hxy⟩
  obtain ⟨⟨g,hg,hgxy,hgℓ⟩,⟨k,hk,hkyx,hkℓ⟩⟩ := (hb ⟨i,hi⟩).2 hxy
  exact ⟨⟨g,mem_iUnion₂.mpr ⟨i,hi,hg⟩,hgxy,hgℓ.trans (hdom ⟨i,hi⟩ _)⟩,
    ⟨k,mem_iUnion₂.mpr ⟨i,hi,hk⟩,hkyx,hkℓ.trans (hdom ⟨i,hi⟩ _)⟩⟩

theorem comp (hR : HasBoundedLabels L h C R) (hS : HasBoundedLabels L h D S)
    (hh : HeightRegular L h) : HasBoundedLabels L h (D * C ∪ C * D) (RelComp R S) := by
  obtain ⟨b,hb,hR⟩ := hR
  obtain ⟨c,hc,hS⟩ := hS
  let B (t : ℕ) := max (c (t + 2 * b t) + b t) (b (t + 2*c t) + c t)
  have hB : Monotone B := by
    intro s t hst
    exact max_le_max
      (Nat.add_le_add (hc (Nat.add_le_add hst (Nat.mul_le_mul_left 2 (hb hst)))) (hb hst))
      (Nat.add_le_add (hb (Nat.add_le_add hst (Nat.mul_le_mul_left 2 (hc hst)))) (hc hst))
  refine ⟨B,hB,?_⟩
  rintro x z ⟨y,hxy,hyz⟩
  obtain ⟨⟨g,hg,hgxy,hgℓ⟩,⟨g',hg',hgyx,hgℓ'⟩⟩ := hR hxy
  obtain ⟨⟨k,hk,hkyz,hkℓ⟩,⟨k',hk',hkzy,hkℓ'⟩⟩ := hS hyz
  have hfy : h y ≤ h x + 2 * b (h x) := by
    rw [← hgxy]
    exact (hh g x).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hgℓ) _)
  have hry : h y ≤ h z + 2 * c (h z) := by
    rw [← hkzy]
    exact (hh k' z).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hkℓ') _)
  refine ⟨⟨k*g,Or.inl (Set.mul_mem_mul hk hg),by rw [mul_smul,hgxy,hkyz],?_⟩,
    ⟨g'*k',Or.inr (Set.mul_mem_mul hg' hk'),by rw [mul_smul,hkzy,hgyx],?_⟩⟩
  · exact (L.len_mul k g).trans (((Nat.add_le_add (hkℓ.trans (hc hfy)) hgℓ)).trans
      (le_max_left _ _))
  · exact (L.len_mul g' k').trans (((Nat.add_le_add (hgℓ'.trans (hb hry)) hkℓ')).trans
      (le_max_right _ _))

theorem finite_class (hR : HasBoundedLabels L h C R) (x : X) : {y | R x y}.Finite := by
  obtain ⟨b,_,hR⟩ := hR
  refine ((L.finite_ball (b (h x))).image (fun g => g • x)).subset ?_
  rintro y hy
  obtain ⟨g,_,hg,hℓ⟩ := (hR hy).1
  exact ⟨g,hℓ,hg⟩

theorem withinOrbit (hR : HasBoundedLabels L h C R) : R ≤ (MulAction.orbitRel G X).r := by
  obtain ⟨b,_,hR⟩ := hR
  rintro x y hxy
  obtain ⟨g,_,hg,_⟩ := (hR hxy).1
  exact (orbitRel_iff_move x y).2 ⟨g,mem_univ _,hg⟩

end HasBoundedLabels

theorem boundedLabels_eq (L : ProperIntegerLength G) (h : X → ℕ) (C : Set G) (h₁ : 1 ∈ C) :
    HasBoundedLabels L h C Eq :=
  ⟨fun _ => 0, monotone_const, by
    rintro x y rfl
    exact ⟨⟨1,h₁,one_smul _ _,L.len_one.le⟩,⟨1,h₁,one_smul _ _,L.len_one.le⟩⟩⟩

theorem boundedLabels_moveRel (L : ProperIntegerLength G) (h : X → ℕ) (C : Finset G)
    (hInv : ∀ g ∈ C, g⁻¹ ∈ C) : HasBoundedLabels L h (C : Set G) (moveRel (C : Set G)) := by
  refine ⟨fun _ => C.sup L.len, monotone_const,?_⟩
  rintro x y ⟨g,hg,rfl⟩
  exact ⟨⟨g,hg,rfl,Finset.le_sup (f := L.len) hg⟩,
    ⟨g⁻¹,hInv g hg,inv_smul_smul _ _,Finset.le_sup (f := L.len) (hInv g hg)⟩⟩

end MetabelianHyperfinite
