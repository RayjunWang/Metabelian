import HirschProof.WeightedStages
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Clopen
import Mathlib.Topology.Bases
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.List

set_option autoImplicit false

open Set Topology TopologicalSpace

namespace LocalHirschHyperfinite
namespace ChartModel

variable {Γ : Type*} [Group Γ] [Countable Γ]

abbrev Layer (Γ : Type*) [Group Γ] := {S : Finset Γ // (1 : Γ) ∉ S}
abbrev Addr (Γ : Type*) [Group Γ] := Layer Γ × Γ
abbrev Palette (cap : Layer Γ → ℕ) (j : Layer Γ) :=
  Fin (max (cap j) (2 * j.val.card) + 1)
abbrev Patterns (cap : Layer Γ → ℕ) := (a : Addr Γ) → Palette cap a.1

def Proper (cap : Layer Γ → ℕ) (p : Patterns cap) : Prop :=
  ∀ (j : Layer Γ) (u : Γ), u ∈ j.val → ∀ v : Γ, p (j,u*v) ≠ p (j,v)

abbrev Space (cap : Layer Γ → ℕ) := {p : Patterns cap // Proper cap p}

variable (cap : Layer Γ → ℕ)

theorem isClosed_proper : IsClosed {p : Patterns cap | Proper cap p} := by
  have he : {p : Patterns cap | Proper cap p} =
      ⋂ j : Layer Γ, ⋂ u : ↥j.val, ⋂ v : Γ,
        {p : Patterns cap | p (j,u.val*v) ≠ p (j,v)} := by
    ext p
    simp [Proper, Subtype.forall]
  rw [he]
  refine isClosed_iInter fun j => isClosed_iInter fun u => isClosed_iInter fun v => ?_
  let f : Patterns cap → Palette cap j × Palette cap j :=
    fun p => (p (j,u.val*v), p (j,v))
  have hf : Continuous f := (continuous_apply (j,u.val*v)).prodMk (continuous_apply (j,v))
  exact (isClosed_discrete {p : Palette cap j × Palette cap j | p.1 ≠ p.2}).preimage hf

instance : CompactSpace (Space cap) :=
  isCompact_iff_compactSpace.mp (isClosed_proper cap).isCompact

instance : SecondCountableTopology (Space cap) := by
  letI : Countable (Addr Γ) := inferInstanceAs (Countable ({s : Finset Γ // (1 : Γ) ∉ s} × Γ))
  letI : SecondCountableTopology (Patterns cap) :=
    inferInstanceAs (SecondCountableTopology ((a : Addr Γ) → Palette cap a.1))
  exact Subtype.secondCountableTopology ({p : Patterns cap | Proper cap p} : Set (Patterns cap))

instance : MetrizableSpace (Space cap) := metrizableSpace_of_t3_secondCountable _

instance : MeasurableSpace (Space cap) := borel _
instance : BorelSpace (Space cap) := ⟨rfl⟩

instance : MulAction Γ (Space cap) where
  smul g z := ⟨fun a => z.val (a.1,a.2*g), by
    intro j u hu v
    change z.val (j,(u*v)*g) ≠ z.val (j,v*g)
    rw [mul_assoc]
    exact z.property j u hu (v*g)⟩
  one_smul z := by
    apply Subtype.ext
    funext a
    change z.val (a.1,a.2 * 1) = z.val a
    rw [mul_one]
  mul_smul g h z := by
    apply Subtype.ext
    funext a
    change z.val (a.1,a.2 * (g*h)) = z.val (a.1,(a.2*g)*h)
    rw [mul_assoc]

@[simp] theorem smul_val (g : Γ) (z : Space cap) (a : Addr Γ) :
    (g • z).val a = z.val (a.1, a.2*g) := rfl

theorem continuous_translate (g : Γ) : Continuous (fun z : Space cap => g • z) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun a => (continuous_apply (a.1,a.2*g)).comp continuous_subtype_val

theorem free (g : Γ) (z : Space cap) (h : g • z = z) : g = 1 := by
  classical
  by_contra! hg
  let j : Layer Γ := ⟨{g}, by simpa using hg.symm⟩
  have hp := z.property j g (Finset.mem_singleton_self _) 1
  apply hp
  have he := congrArg (fun p : Space cap => p.val (j,1)) h
  change z.val (j,1*g) = z.val (j,1) at he
  rwa [mul_one, ← one_mul g]

/-- A finite word pattern at each layer is fixed by requiring equality at its observed sites. -/
def cylinder (a : Finset (Addr Γ)) (z : Space cap) : Set (Space cap) :=
  {y | ∀ i ∈ a, y.val i = z.val i}

theorem isClopen_cylinder (a : Finset (Addr Γ)) (z : Space cap) : IsClopen (cylinder cap a z) := by
  have he : cylinder cap a z =
      ⋂ i : ↥a, (fun y : Space cap => y.val i.val) ⁻¹' {z.val i.val} := by
    ext y
    simp [cylinder, Subtype.forall]
  rw [he]
  apply isClopen_iInter_of_finite
  intro i
  exact ⟨(isClosed_discrete _).preimage ((continuous_apply i.val).comp continuous_subtype_val),
    (isOpen_discrete _).preimage ((continuous_apply i.val).comp continuous_subtype_val)⟩

theorem cylinder_in_open {O : Set (Space cap)} (hO : IsOpen O) {z : Space cap}
    (hz : z ∈ O) : ∃ a : Finset (Addr Γ), cylinder cap a z ⊆ O := by
  classical
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp hO
  let B (a : Addr Γ) : Set (Set (Palette cap a.1)) := {s | ∃ x, s = {x}}
  have hB (a : Addr Γ) : IsTopologicalBasis (B a) := isTopologicalBasis_singletons _
  obtain ⟨U',⟨V,T,hV,rfl⟩,hz',hsub⟩ :=
    (isTopologicalBasis_pi hB).exists_subset_of_mem_open hz hU
  refine ⟨T, fun y hy => hsub ?_⟩
  intro i hi
  simpa only [show y.val i = z.val i from hy i hi] using hz' i hi

theorem clopen_basis :
    IsTopologicalBasis {U : Set (Space cap) | IsClopen U} := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · exact fun U hU => hU.2
  · intro z U hz hU
    obtain ⟨a,ha⟩ := cylinder_in_open cap hU hz
    exact ⟨cylinder cap a z, isClopen_cylinder cap a z, fun _ _ => rfl, ha⟩

/-- On the compact chart every continuous discrete-valued rule has a finite window. -/
theorem finite_window {V : Type*} [TopologicalSpace V] [DiscreteTopology V]
    (f : Space cap → V) (hf : Continuous f) :
    ∃ a : Finset (Addr Γ), ∀ x y : Space cap,
      (∀ i ∈ a, x.val i = y.val i) → f x = f y := by
  classical
  have hcell (z : Space cap) : ∃ a : Finset (Addr Γ),
      cylinder cap a z ⊆ f ⁻¹' {f z} :=
    cylinder_in_open cap ((isOpen_discrete _).preimage hf) rfl
  choose supp hsupp using hcell
  have hcover : (univ : Set (Space cap)) ⊆ ⋃ z : Space cap, cylinder cap (supp z) z := by
    intro z _
    exact mem_iUnion.mpr ⟨z,fun _ _ => rfl⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover
    (fun z : Space cap => cylinder cap (supp z) z)
    (fun z => (isClopen_cylinder cap (supp z) z).2) hcover
  refine ⟨T.biUnion supp, fun x y hxy => ?_⟩
  have h := hT (mem_univ x)
  simp only [mem_iUnion] at h
  obtain ⟨z,hz,hxz⟩ := h
  have hyz : y ∈ cylinder cap (supp z) z := fun i hi =>
    (hxy i (Finset.mem_biUnion.mpr ⟨z,hz,hi⟩)).symm.trans (hxz i hi)
  exact (hsupp z hxz).trans (hsupp z hyz).symm

end ChartModel
end LocalHirschHyperfinite
