import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

variable {X I : Type*}

/-- A partial equivalence relation. Its domain is read from the diagonal. -/
structure Row (X : Type*) where
  rel : X → X → Prop
  symm : ∀ ⦃x y⦄, rel x y → rel y x
  trans : ∀ ⦃x y z⦄, rel x y → rel y z → rel x z

namespace Row

def assigned (R : Row X) (x : X) : Prop := R.rel x x

theorem left_assigned (R : Row X) {x y : X} (h : R.rel x y) : R.assigned x :=
  R.trans h (R.symm h)

theorem right_assigned (R : Row X) {x y : X} (h : R.rel x y) : R.assigned y :=
  R.left_assigned (R.symm h)

def empty : Row X where
  rel := fun _ _ => False
  symm := by intro _ _ h; exact h
  trans := by intro _ _ _ h _; exact h

def diagonal : Row X where
  rel := Eq
  symm := by intro _ _ h; exact h.symm
  trans := by intro _ _ _ h h'; exact h.trans h'

theorem diagonal_assigned (x : X) : (diagonal : Row X).assigned x := rfl

/-- Classes already assigned in the old row stay exactly as they were. -/
def Frozen (R S : Row X) : Prop :=
  R.rel ≤ S.rel ∧ ∀ ⦃x y⦄, R.assigned x → S.rel x y → R.rel x y

theorem Frozen.refl (R : Row X) : R.Frozen R := by
  exact ⟨le_rfl, by intro _ _ _ h; exact h⟩

theorem Frozen.trans {R S T : Row X} (hRS : R.Frozen S) (hST : S.Frozen T) :
    R.Frozen T := by
  refine ⟨hRS.1.trans hST.1, ?_⟩
  intro x y hx hxy
  exact hRS.2 hx (hST.2 (hRS.1 x x hx) hxy)

theorem Frozen.assigned_mono {R S : Row X} (h : R.Frozen S) {x : X}
    (hx : R.assigned x) : S.assigned x := h.1 x x hx

/-- Add the new row on the points still unassigned in the old one. -/
def append (R S : Row X) : Row X where
  rel x y := R.rel x y ∨ ¬R.assigned x ∧ ¬R.assigned y ∧ S.rel x y
  symm := by
    intro x y h
    rcases h with h | ⟨hx, hy, hxy⟩
    · exact Or.inl (R.symm h)
    · exact Or.inr ⟨hy, hx, S.symm hxy⟩
  trans := by
    intro x y z hxy hyz
    rcases hxy with hxy | ⟨hx, hy, hxy⟩ <;>
      rcases hyz with hyz | ⟨hy', hz, hyz⟩
    · exact Or.inl (R.trans hxy hyz)
    · exact (hy' (R.right_assigned hxy)).elim
    · exact (hy (R.left_assigned hyz)).elim
    · exact Or.inr ⟨hx, hz, S.trans hxy hyz⟩

theorem frozen_append (R S : Row X) : R.Frozen (R.append S) := by
  refine ⟨fun _ _ h => Or.inl h, ?_⟩
  intro x y hx h
  rcases h with h | ⟨hx', _, _⟩
  · exact h
  · exact (hx' hx).elim

theorem assigned_append (R S : Row X) (x : X) :
    (R.append S).assigned x ↔ R.assigned x ∨ S.assigned x := by
  change R.assigned x ∨ ¬R.assigned x ∧ ¬R.assigned x ∧ S.assigned x ↔ _
  by_cases hx : R.assigned x <;> simp [hx]

/-- Insert the newly assigned classes of an input row into its carrier. -/
def insertInput (carrier newInput : Row X) : Row X :=
  carrier.append newInput

theorem insertInput_assigned_iff {oldInput newInput carrier : Row X}
    (hGrow : oldInput.Frozen newInput)
    (hDom : ∀ x, carrier.assigned x ↔ oldInput.assigned x) (x : X) :
    (carrier.insertInput newInput).assigned x ↔ newInput.assigned x := by
  rw [insertInput, assigned_append, hDom x, or_iff_right_of_imp]
  exact hGrow.assigned_mono

theorem insertInput_contains {oldInput newInput carrier : Row X}
    (hGrow : oldInput.Frozen newInput)
    (hDom : ∀ x, carrier.assigned x ↔ oldInput.assigned x)
    (hContains : oldInput.rel ≤ carrier.rel) :
    newInput.rel ≤ (carrier.insertInput newInput).rel := by
  intro x y hxy
  by_cases hx : carrier.assigned x
  · exact Or.inl (hContains x y (hGrow.2 ((hDom x).mp hx) hxy))
  · have hy : ¬carrier.assigned y := by
      intro hy
      exact hx ((hDom x).mpr (oldInput.right_assigned (hGrow.2
        ((hDom y).mp hy) (newInput.symm hxy))))
    exact Or.inr ⟨hx, hy, hxy⟩

end Row

/-- The carrier saturation of the seed, followed by alternating moves and
carrier saturations. The first coordinate names a seed cell. -/
def wave (B : X → X → Prop) (R : Row X) (S : X → X → Prop) :
    ℕ → X → X → Prop
  | 0, p, x => ∃ z, S p z ∧ R.rel z x
  | i + 1, p, x => ∃ z y, wave B R S i p z ∧ B z y ∧ R.rel y x

theorem wave_saturated (B : X → X → Prop) (R : Row X) (S : X → X → Prop)
    {i : ℕ} {p x y : X} (hx : wave B R S i p x) (hxy : R.rel x y) :
    wave B R S i p y := by
  cases i with
  | zero =>
    obtain ⟨z, hs, hr⟩ := hx
    exact ⟨z, hs, R.trans hr hxy⟩
  | succ i =>
    obtain ⟨z, v, hz, hb, hr⟩ := hx
    exact ⟨z, v, hz, hb, R.trans hr hxy⟩

theorem wave_assigned (B : X → X → Prop) (R : Row X) (S : X → X → Prop)
    {i : ℕ} {p x : X} (h : wave B R S i p x) : R.assigned x := by
  cases i with
  | zero =>
    obtain ⟨_, _, h⟩ := h
    exact R.right_assigned h
  | succ i =>
    obtain ⟨_, _, _, _, h⟩ := h
    exact R.right_assigned h

theorem wave_step (B : X → X → Prop) (R : Row X) (S : X → X → Prop)
    {i : ℕ} {p x y : X} (hx : wave B R S i p x) (hxy : B x y) (hy : R.assigned y) :
    wave B R S (i + 1) p y :=
  ⟨x, y, hx, hxy, hy⟩

theorem wave_mono (B : X → X → Prop) (R : Row X) (S : X → X → Prop)
    (hB : ∀ x, B x x) {i i' : ℕ} (h : i ≤ i') :
    ∀ p x, wave B R S i p x → wave B R S i' p x := by
  induction h with
  | refl => exact fun _ _ hx => hx
  | @step i' h ih =>
    intro p x hx
    exact wave_step B R S (ih p x hx) (hB x) (wave_assigned B R S (ih p x hx))

theorem wave_seed_congr (B : X → X → Prop) (R : Row X) (S : X → X → Prop)
    {p q : X} (hS : ∀ z, S p z ↔ S q z) (i : ℕ) (x : X) :
    wave B R S i p x ↔ wave B R S i q x := by
  induction i generalizing x with
  | zero => simp only [wave, hS]
  | succ i ih => simp only [wave, ih]

/-- A wave relation whose intersecting columns are identical. -/
def Coherent (W : X → X → Prop) : Prop :=
  ∀ ⦃p q x⦄, W p x → W q x → ∀ y, W p y ↔ W q y

/-- The partial equivalence relation on the union of the wave columns. -/
def waveRow (W : X → X → Prop) (hW : Coherent W) : Row X where
  rel x y := ∃ p, W p x ∧ W p y
  symm := by
    rintro x y ⟨p, hx, hy⟩
    exact ⟨p, hy, hx⟩
  trans := by
    rintro x y z ⟨p, hx, hy⟩ ⟨q, hy', hz⟩
    exact ⟨p, hx, (hW hy hy' z).mpr hz⟩

/-- Merge entire carrier classes contained in a wave column. -/
def merge (R : Row X) (W : X → X → Prop) (hW : Coherent W)
    (hSat : ∀ ⦃p x y⦄, W p x → R.rel x y → W p y) : Row X where
  rel x y := R.rel x y ∨ (waveRow W hW).rel x y
  symm := by
    intro _ _ h
    exact h.elim (fun h => Or.inl (R.symm h)) (fun h => Or.inr ((waveRow W hW).symm h))
  trans := by
    intro x y z hxy hyz
    rcases hxy with hxy | ⟨p, hpx, hpy⟩ <;> rcases hyz with hyz | ⟨q, hqy, hqz⟩
    · exact Or.inl (R.trans hxy hyz)
    · exact Or.inr ⟨q, hSat hqy (R.symm hxy), hqz⟩
    · exact Or.inr ⟨p, hpx, hSat hpy hyz⟩
    · exact Or.inr ⟨p, hpx, (hW hpy hqy z).mpr hqz⟩

theorem le_merge (R : Row X) (W : X → X → Prop) (hW : Coherent W)
    (hSat : ∀ ⦃p x y⦄, W p x → R.rel x y → W p y) :
    R.rel ≤ (merge R W hW hSat).rel := fun _ _ h => Or.inl h

theorem assigned_merge (R : Row X) (W : X → X → Prop) (hW : Coherent W)
    (hSat : ∀ ⦃p x y⦄, W p x → R.rel x y → W p y)
    (hDom : ∀ ⦃p x⦄, W p x → R.assigned x) (x : X) :
    (merge R W hW hSat).assigned x ↔ R.assigned x := by
  constructor
  · rintro (h | ⟨_, hx, _⟩)
    · exact h
    · exact hDom hx
  · exact fun h => Or.inl h

section Priority

variable [LinearOrder I]

def reaches (W : I → X → X → Prop) (i : I) (x : X) : Prop := ∃ p, W i p x

/-- A point belongs to the first family whose wave reaches it. -/
def first (W : I → X → X → Prop) (i : I) (x : X) : Prop :=
  reaches W i x ∧ ∀ j < i, ¬reaches W j x

theorem first_unique {W : I → X → X → Prop} {i j : I} {x : X}
    (hi : first W i x) (hj : first W j x) : i = j :=
  le_antisymm (le_of_not_gt fun hij => hi.2 j hij hj.1)
    (le_of_not_gt fun hji => hj.2 i hji hi.1)

theorem exists_first [Fintype I] {W : I → X → X → Prop} {x : X}
    (hx : ∃ i, reaches W i x) : ∃ i, first W i x := by
  classical
  let T := Finset.univ.filter fun i => reaches W i x
  have hT : T.Nonempty := by
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hMin : T.min' hT ∈ T := Finset.min'_mem T hT
  refine ⟨T.min' hT, by simpa [T] using hMin, ?_⟩
  intro j hj hreach
  exact not_lt_of_ge (Finset.min'_le T j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)) hj

/-- Assign each reached point to the first wave family that reaches it. -/
def priorityRow (W : I → X → X → Prop) (hW : ∀ i, Coherent (W i)) : Row X where
  rel x y := ∃ i, first W i x ∧ first W i y ∧ ∃ p, W i p x ∧ W i p y
  symm := by
    rintro x y ⟨i, hx, hy, p, hpx, hpy⟩
    exact ⟨i, hy, hx, p, hpy, hpx⟩
  trans := by
    rintro x y z ⟨i, hx, hy, p, hpx, hpy⟩ ⟨j, hy', hz, q, hqy, hqz⟩
    have h := first_unique hy hy'
    subst j
    exact ⟨i, hx, hz, p, hpx, (hW i hpy hqy z).mpr hqz⟩

theorem priority_assigned_iff [Fintype I] (W : I → X → X → Prop)
    (hW : ∀ i, Coherent (W i)) (x : X) :
    (priorityRow W hW).assigned x ↔ ∃ i, reaches W i x := by
  constructor
  · rintro ⟨i, hx, _, _, _, _⟩
    exact ⟨i, hx.1⟩
  · intro h
    obtain ⟨i, hi⟩ := exists_first h
    obtain ⟨p, hp⟩ := hi.1
    exact ⟨i, hi, hi, p, hp, hp⟩

/-- One wave contains exactly one endpoint of a pair. -/
def boundary (W : X → X → Prop) (x y : X) : Prop :=
  ∃ p, (W p x ∧ ¬W p y) ∨ (W p y ∧ ¬W p x)

theorem boundary_not_related {R : Row X} {W : X → X → Prop} {x y : X}
    (hSat : ∀ ⦃p x y⦄, W p x → R.rel x y → W p y)
    (h : boundary W x y) : ¬R.rel x y := by
  rintro hxy
  obtain ⟨p, (⟨hx, hy⟩ | ⟨hy, hx⟩)⟩ := h
  · exact hy (hSat hx hxy)
  · exact hx (hSat hy (R.symm hxy))

theorem boundary_of_assigned_split [Fintype I] {W : I → X → X → Prop}
    (hW : ∀ i, Coherent (W i)) {x y : X}
    (hOne : (priorityRow W hW).assigned x ∨ (priorityRow W hW).assigned y)
    (hSplit : ¬(priorityRow W hW).rel x y) : ∃ i, boundary (W i) x y := by
  classical
  by_cases hx : (priorityRow W hW).assigned x
  · obtain ⟨i, hix⟩ := exists_first ((priority_assigned_iff W hW x).mp hx)
    obtain ⟨p, hpx⟩ := hix.1
    by_cases hy : (priorityRow W hW).assigned y
    · obtain ⟨j, hjy⟩ := exists_first ((priority_assigned_iff W hW y).mp hy)
      obtain ⟨q, hqy⟩ := hjy.1
      rcases lt_trichotomy i j with hij | hij | hji
      · exact ⟨i, p, Or.inl ⟨hpx, fun hy => hjy.2 i hij ⟨p, hy⟩⟩⟩
      · subst j
        exact ⟨i, p, Or.inl ⟨hpx, fun hp => hSplit ⟨i, hix, hjy, p, hpx, hp⟩⟩⟩
      · exact ⟨j, q, Or.inr ⟨hqy, fun hx => hix.2 j hji ⟨q, hx⟩⟩⟩
    · exact ⟨i, p, Or.inl ⟨hpx, fun hp =>
        hy ((priority_assigned_iff W hW y).mpr ⟨i, p, hp⟩)⟩⟩
  · obtain ⟨i, hiy⟩ := exists_first
      ((priority_assigned_iff W hW y).mp (hOne.resolve_left hx))
    obtain ⟨p, hpy⟩ := hiy.1
    exact ⟨i, p, Or.inr ⟨hpy, fun hp =>
      hx ((priority_assigned_iff W hW x).mpr ⟨i, p, hp⟩)⟩⟩

/-- Once both endpoints lie in the same wave, no wave in that family can
contain exactly one of them. -/
theorem not_boundary_of_together {W : X → X → Prop} (hW : Coherent W)
    {p x y : X} (hx : W p x) (hy : W p y) : ¬boundary W x y := by
  rintro ⟨q, (⟨hx', hy'⟩ | ⟨hy', hx'⟩)⟩
  · exact hy' ((hW hx hx' y).mp hy)
  · exact hx' ((hW hy hy' x).mp hx)

end Priority
end MetabelianHyperfinite.Recursive
