import MetabelianProof.CutOverlay

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set LocalHirschHyperfinite

variable {G X I : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

def parity (c : I → ℤ) (i : I) : Fin 2 := ⟨(c i % 2).toNat, by
  have h₀ := Int.emod_nonneg (c i) (by decide : (2 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos (c i) (by decide : (0 : ℤ) < 2)
  omega⟩

def parityCoords (j : I → Fin 2) (i : I) : ℤ := (j i).val

theorem sameParity_parity (c : I → ℤ) : SameParity (parityCoords (parity c)) c := by
  intro i
  change (((c i % 2).toNat : ℕ) : ℤ) % 2 = c i % 2
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), Int.emod_emod]

structure State (D : BorelNear X) (a : ℕ) (Y : Set X) (S : Finset G) (A : Set G)
    (I : Type*) (B : ℕ) where
  families : I → CellFamily G X
  labels : Finset G
  labels_mem : ∀ g ∈ labels, g ∈ A
  support_subset : ∀ i, (families i).support ⊆ Y
  separated : ∀ i, (families i).Separated (moveRel (S : Set G))
  moves : ∀ i ⦃x y⦄, (families i).rel x y → moveRel (labels : Set G) x y
  bounded : ∀ i, D.boundComp (translated (fun j : S => (j : G)) (families i).support) a B

variable {D : BorelNear X} {a : ℕ} {Y : Set X} {S : Finset G} {A : Set G} {B : ℕ}

def State.uncovered (F : State D a Y S A I B) : Set X :=
  Y \ ⋃ i, (F.families i).support

def State.Protects (F : State D a Y S A I B) (Z : Set X) (C : ℕ) : Prop :=
  ∀ ⦃x y⦄, x ∈ Z → D.comp a F.uncovered x y → D.near C x y

theorem State.uncovered_antitone {B' : ℕ} {F : State D a Y S A I B} {F' : State D a Y S A I B'}
    (h : ∀ i, (F.families i).support ⊆ (F'.families i).support) : F'.uncovered ⊆ F.uncovered := by
  rintro x ⟨hx, hN⟩
  refine ⟨hx, ?_⟩
  intro hmem
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
  exact hN (Set.mem_iUnion.mpr ⟨i, h i hi⟩)

theorem State.protects_mono {B' C C' : ℕ} {F : State D a Y S A I B} {F' : State D a Y S A I B'}
    {Z' Z : Set X} (hC : C ≤ C') (hZ : Z' ⊆ Z)
    (h : ∀ i, (F.families i).support ⊆ (F'.families i).support) (hP : F.Protects Z C) :
    F'.Protects Z' C' := by
  intro x y hx hxy
  exact D.mono hC (hP (hZ hx) (D.comp_mono (State.uncovered_antitone h) le_rfl hxy))

def emptyCell : CellFamily G X where
  support := ∅
  rel := fun _ _ => False
  measurable_support := MeasurableSet.empty
  measurable_rel := MeasurableSet.empty
  endpoints_mem := by rintro _ _ ⟨⟩
  refl := by rintro _ ⟨⟩
  symm := by rintro _ _ ⟨⟩
  trans := by rintro _ _ _ ⟨⟩
  finite_class := fun _ => Set.finite_empty
  within_orbit := by rintro _ _ ⟨⟩

def State.empty : State D a Y S A I 0 where
  families := fun _ => emptyCell
  labels := ∅
  labels_mem := by simp
  support_subset := fun _ => Set.empty_subset _
  separated := by intro i x y hx; exact hx.elim
  moves := by intro i x y h; exact h.elim
  bounded := by rintro i x y ⟨⟨_, h⟩, _⟩; exact h.elim

end MetabelianHyperfinite.Cut
