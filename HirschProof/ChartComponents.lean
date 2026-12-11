import HirschProof.ChartExtensions
import Definitions.Def_LocalHirsch20261125

set_option autoImplicit false

open Set Topology TopologicalSpace

namespace LocalHirschHyperfinite
universe u

section Moves
variable {G X : Type*} [Group G] [MulAction G X]

def TestEdge (K : Finset G) (U : Set X) (x y : X) : Prop :=
  x ∈ U ∧ y ∈ U ∧ ∃ g ∈ K, g • x = y

def TestComponent (K : Finset G) (U : Set X) (x y : X) : Prop :=
  x ∈ U ∧ Relation.ReflTransGen (TestEdge K U) x y

variable [Countable G] [MeasurableSpace X] [MeasurableEq X]

theorem wordNear_one_iff_move (K : Finset G) (hK : SymmetricMoves K) (h1 : (1 : G) ∈ K)
    (hact : BorelAction G X) {x y : X} :
    (wordNear K hK hact).near 1 x y ↔ ∃ g ∈ K, g • x = y := by
  constructor
  · rintro ⟨a,ha,h⟩
    cases h with
    | nil => exact ⟨1,h1,one_smul _ _⟩
    | @cons u v w a b hstep htail =>
      have hap : a = 1 := hstep.1
      have hz : b = 0 := by omega
      have hvw := htail.zero_eq (fun e => by have := e.1; omega) hz
      obtain ⟨g,hg,heq⟩ := hstep.2
      exact ⟨g,hg,heq.trans hvw⟩
  · rintro ⟨g,hg,he⟩
    rw [← he]
    exact wordNear_generator K hK hact hg x

theorem wordNear_comp_iff_testComponent (K : Finset G) (hK : SymmetricMoves K) (h1 : (1 : G) ∈ K)
    (hact : BorelAction G X) (U : Set X) (x y : X) :
    (wordNear K hK hact).comp 1 U x y ↔ TestComponent K U x y := by
  have he : (wordNear K hK hact).edge 1 U = TestEdge K U := by
    funext x y
    apply propext
    exact and_congr_right fun _ => and_congr_right fun _ => wordNear_one_iff_move K hK h1 hact
  change x ∈ U ∧ Relation.ReflTransGen ((wordNear K hK hact).edge 1 U) x y ↔ _
  rw [he]
  rfl

end Moves

/-- The clopen finite-component form of the dynamic dimension bound for compact free actions. -/
def CompactClopenDADLE (G : Type u) [Group G] (d : ℕ) : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z] [MulAction G Z],
    IsTopologicalBasis {U : Set Z | IsClopen U} →
    (∀ g : G, Continuous (fun z : Z => g • z)) →
    (∀ g : G, ∀ z : Z, g • z = z → g = 1) →
    ∀ (K : Finset G), SymmetricMoves K →
    ∃ U : Fin (d+1) → Set Z,
      (∀ i, IsClopen (U i)) ∧ (∀ z, ∃ i, z ∈ U i) ∧
      ∃ N : ℕ, ∀ i z, ∃ F : Finset Z, F.card ≤ N ∧
        ∀ w, TestComponent K (U i) z w → w ∈ F

namespace ChartModel
variable {Γ : Type*} [Group Γ] [Countable Γ] (cap : Layer Γ → ℕ)

theorem smul_injective (z : Space cap) :
    Function.Injective (fun g : Γ => g • z) := by
  intro g h he
  change g • z = h • z at he
  have hh : (h⁻¹*g) • z = z := by rw [mul_smul,he,inv_smul_smul]
  have hp := free cap _ _ hh
  have hp' := congrArg (fun q : Γ => h*q) hp
  simpa using hp'

theorem components_in_wordBall (K : Finset Γ) (hK : SymmetricMoves K) (h1 : (1 : Γ) ∈ K)
    {U : Set (Space cap)} {N : ℕ}
    (hsmall : ∀ z, ∃ F : Finset (Space cap), F.card ≤ N ∧
      ∀ w, TestComponent K U z w → w ∈ F)
    {z w : Space cap} (h : TestComponent K U z w) :
    ∃ g ∈ wordBall K N, g • z = w := by
  have hact : BorelAction Γ (Space cap) := fun g => (continuous_translate cap g).measurable
  let D : BorelNear (Space cap) := wordNear K hK hact
  have small (z : Space cap) : ∃ F : Finset (Space cap), F.card ≤ N ∧
      ∀ w, D.comp 1 U z w → w ∈ F := by
    obtain ⟨F,hF,hh⟩ := hsmall z
    exact ⟨F,hF,fun w h => hh w ((wordNear_comp_iff_testComponent K hK h1 hact U z w).mp h)⟩
  have hn : D.near (1*N) z w := D.boundComp_of_small small
    ((wordNear_comp_iff_testComponent K hK h1 hact U z w).mpr h)
  obtain ⟨a,ha,hw⟩ := hn
  obtain ⟨g,hg,he⟩ := hw.exists_wordBall K (fun h => ⟨by have := h.1; omega,h.2⟩)
  exact ⟨g,wordBall_mono K (by simpa using ha) hg,he⟩

theorem test_trans {K : Finset Γ} {U : Set (Space cap)} {z w y : Space cap}
    (h : TestComponent K U z w) (h' : TestComponent K U w y) : TestComponent K U z y :=
  ⟨h.1,h.2.trans h'.2⟩

theorem test_symm {K : Finset Γ} (hK : SymmetricMoves K) {U : Set (Space cap)}
    {z w : Space cap} (h : TestComponent K U z w) : TestComponent K U w z := by
  have he : Symmetric (TestEdge K U) := fun x y e => by
    obtain ⟨g,hg,he⟩ := e.2.2
    exact ⟨e.2.1,e.1,g⁻¹,hK hg,by rw [← he,inv_smul_smul]⟩
  have hh : w ∈ U := by
    obtain ⟨hz,p⟩ := h
    cases p with
    | refl => exact hz
    | tail _ e => exact e.2.1
  have rev {a b : Space cap} (p : Relation.ReflTransGen (TestEdge K U) a b) :
      Relation.ReflTransGen (TestEdge K U) b a := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact (Relation.ReflTransGen.single (he e)).trans ih
  exact ⟨hh,rev h.2⟩

/-- A finite displacement table determines components from finitely many membership tests. -/
theorem components_agree (K V : Finset Γ) (h1 : (1 : Γ) ∈ V)
    (U : Set (Space cap))
    (hV : ∀ x y, TestComponent K U x y → ∃ g ∈ V, g • x = y)
    {z z' : Space cap} (hs : ∀ g ∈ V, g • z ∈ U ↔ g • z' ∈ U)
    (g : Γ) :
    TestComponent K U z (g • z) ↔ TestComponent K U z' (g • z') := by
  suffices move : ∀ (z z' : Space cap),
      (∀ g ∈ V, g • z ∈ U ↔ g • z' ∈ U) →
      TestComponent K U z (g • z) → TestComponent K U z' (g • z') by
    exact ⟨move z z' hs,move z' z (fun g hg => (hs g hg).symm)⟩
  intro z z' hh h
  have hz' : z' ∈ U := by
    have he := hh 1 h1
    simpa only [one_smul] using he.mp (by simpa only [one_smul] using h.1)
  obtain ⟨hz,p⟩ := h
  have transfer {w : Space cap} (p : Relation.ReflTransGen (TestEdge K U) z w) :
      ∀ a : Γ, a • z = w → Relation.ReflTransGen (TestEdge K U) z' (a • z') := by
    induction p with
    | refl =>
      intro a ha
      rw [free cap a z ha,one_smul]
    | @tail x y p e ih =>
      intro b hb
      obtain ⟨a,ha,haz⟩ := hV z x ⟨hz,p⟩
      obtain ⟨t,ht,hte⟩ := e.2.2
      have hbV : b ∈ V := by
        obtain ⟨v,hv,hve⟩ := hV z y ⟨hz,p.tail e⟩
        exact (smul_injective cap z (hve.trans hb.symm)) ▸ hv
      have hba : t*a = b := smul_injective cap z (by
        change (t*a) • z = b • z
        rw [mul_smul,haz,hte,hb])
      apply (ih a haz).tail
      refine ⟨(hh a ha).mp (haz ▸ e.1),(hh b hbV).mp (hb ▸ e.2.1),t,ht,?_⟩
      rw [← mul_smul,hba]
  exact ⟨hz',transfer p g rfl⟩

end ChartModel
end LocalHirschHyperfinite
