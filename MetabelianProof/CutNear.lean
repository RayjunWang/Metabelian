import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card

set_option autoImplicit false

namespace LocalHirschHyperfinite

open Set

/-- An integer-valued extended orbit metric, encoded by its closed balls.
The maps enumerate possible displacements. Uniform finiteness of each ball
is kept separate from this countable enumeration. -/
structure BorelNear (X : Type*) [MeasurableSpace X] where
  near : ℕ → X → X → Prop
  refl : ∀ r x, near r x x
  symm : ∀ r {x y}, near r x y → near r y x
  mono : ∀ {r s}, r ≤ s → ∀ {x y}, near r x y → near s x y
  triangle : ∀ {r s x y z}, near r x y → near s y z → near (r+s) x z
  zero : ∀ {x y}, near 0 x y → x = y
  borel : ∀ r, MeasurableSet {p : X × X | near r p.1 p.2}
  moves : ℕ → X → X
  measurable_moves : ∀ i, Measurable (moves i)
  moves_cover : ∀ {r x y}, near r x y → ∃ i, moves i x = y
  uniformly_finite : ∀ r, ∃ N : ℕ, ∀ x, ∃ t : Finset X, t.card ≤ N ∧
    ∀ y, near r x y → y ∈ t

namespace BorelNear

variable {X : Type*} [MeasurableSpace X] (D : BorelNear X)

def bounded (A : Set X) (r : ℕ) : Prop :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ A → D.near r x y

def ball (x : X) (r : ℕ) : Set X := {y | D.near r x y}

def thicken (A : Set X) (r : ℕ) : Set X :=
  {x | ∃ y ∈ A, D.near r x y}

theorem subset_thicken (A : Set X) (r : ℕ) : A ⊆ D.thicken A r :=
  fun x hx => ⟨x,hx,D.refl r x⟩

theorem thicken_mono_set {A B : Set X} (h : A ⊆ B) (r : ℕ) :
    D.thicken A r ⊆ D.thicken B r :=
  fun _ ⟨y,hy,hxy⟩ => ⟨y,h hy,hxy⟩

theorem thicken_mono_radius (A : Set X) {r s : ℕ} (h : r ≤ s) :
    D.thicken A r ⊆ D.thicken A s :=
  fun _ ⟨y,hy,hxy⟩ => ⟨y,hy,D.mono h hxy⟩

theorem thicken_thicken (A : Set X) (r s : ℕ) :
    D.thicken (D.thicken A r) s ⊆ D.thicken A (s+r) := by
  rintro x ⟨y,⟨z,hz,hyz⟩,hxy⟩
  exact ⟨z,hz,D.triangle hxy hyz⟩

def edge (r : ℕ) (A : Set X) (x y : X) : Prop :=
  x ∈ A ∧ y ∈ A ∧ D.near r x y

/-- Reachability by finitely many radius-r steps internal to A. -/
def comp (r : ℕ) (A : Set X) (x y : X) : Prop :=
  x ∈ A ∧ Relation.ReflTransGen (D.edge r A) x y

theorem comp_start {r : ℕ} {A : Set X} {x y : X} (h : D.comp r A x y) : x ∈ A :=
  h.1

theorem comp_end {r : ℕ} {A : Set X} {x y : X} (h : D.comp r A x y) : y ∈ A := by
  rcases h with ⟨hx,h⟩
  cases h
  · exact hx
  · exact ‹D.edge r A _ _›.2.1

theorem comp_refl {r : ℕ} {A : Set X} {x : X} (h : x ∈ A) : D.comp r A x x :=
  ⟨h,.refl⟩

theorem comp_single {r : ℕ} {A : Set X} {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) (h : D.near r x y) : D.comp r A x y :=
  ⟨hx,.single ⟨hx,hy,h⟩⟩

theorem comp_trans {r : ℕ} {A : Set X} {x y z : X}
    (h : D.comp r A x y) (h' : D.comp r A y z) : D.comp r A x z :=
  ⟨h.1,h.2.trans h'.2⟩

theorem comp_symm {r : ℕ} {A : Set X} {x y : X}
    (h : D.comp r A x y) : D.comp r A y x := by
  refine ⟨D.comp_end h,?_⟩
  rcases h with ⟨_,h⟩
  induction h with
  | refl => exact .refl
  | tail h e ih => exact (Relation.ReflTransGen.single ⟨e.2.1,e.1,D.symm r e.2.2⟩).trans ih

theorem comp_map {Y : Type*} [MeasurableSpace Y] {B : BorelNear Y}
    {A : Set X} {U : Set Y} {r s : ℕ} (f : X → Y) (hf : MapsTo f A U)
    (hstep : ∀ ⦃x y⦄, x ∈ A → y ∈ A → D.near r x y → B.near s (f x) (f y))
    {x y : X} (h : D.comp r A x y) : B.comp s U (f x) (f y) := by
  refine ⟨hf h.1,?_⟩
  rcases h with ⟨_,h⟩
  induction h with
  | refl => exact .refl
  | tail h e ih => exact ih.tail ⟨hf e.1,hf e.2.1,hstep e.1 e.2.1 e.2.2⟩

theorem comp_mono {A B : Set X} {r s : ℕ} (h : A ⊆ B) (hrs : r ≤ s)
    {x y : X} (hp : D.comp r A x y) : D.comp s B x y := by
  apply D.comp_map (id : X → X) h _ hp
  intro u v _ _ huv
  exact D.mono hrs huv

def boundComp (A : Set X) (r b : ℕ) : Prop :=
  ∀ ⦃x y⦄, D.comp r A x y → D.near b x y

theorem boundComp_mono {A B : Set X} {r s b c : ℕ}
    (hAB : A ⊆ B) (hrs : r ≤ s) (hbc : b ≤ c) (h : D.boundComp B s b) :
    D.boundComp A r c := by
  intro x y hxy
  exact D.mono hbc (h (D.comp_mono hAB hrs hxy))

theorem exists_near_of_comp {A : Set X} {r : ℕ} {x y : X} (h : D.comp r A x y) :
    ∃ n, D.near n x y := by
  rcases h with ⟨_,h⟩
  induction h with
  | refl => exact ⟨0,D.refl 0 x⟩
  | tail h e ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+r,D.triangle hk e.2.2⟩

theorem ball_finite (r : ℕ) (x : X) : (D.ball x r).Finite := by
  obtain ⟨_,h⟩ := D.uniformly_finite r
  obtain ⟨t,_,ht⟩ := h x
  exact t.finite_toSet.subset (fun y hy => ht y hy)

theorem measurableSet_ball (r : ℕ) (x : X) : MeasurableSet (D.ball x r) :=
  (D.borel r).preimage (measurable_const.prodMk measurable_id)

theorem measurableSet_thicken {A : Set X} (hA : MeasurableSet A) (r : ℕ) :
    MeasurableSet (D.thicken A r) := by
  have heq : D.thicken A r = ⋃ i : ℕ,
      {x | D.moves i x ∈ A ∧ D.near r x (D.moves i x)} := by
    ext x
    simp only [thicken,mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨y,hy,hxy⟩
      obtain ⟨i,rfl⟩ := D.moves_cover hxy
      exact ⟨i,hy,hxy⟩
    · rintro ⟨i,hi,hxy⟩
      exact ⟨D.moves i x,hi,hxy⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro i
  exact (hA.preimage (D.measurable_moves i)).inter
    ((D.borel r).preimage (measurable_id.prodMk (D.measurable_moves i)))

private def traceEnd (D : BorelNear X) : List ℕ → X → X
  | [], x => x
  | i :: w, x => traceEnd D w (D.moves i x)

private def traceGood (D : BorelNear X) (r : ℕ) (A : Set X) : List ℕ → X → Prop
  | [], x => x ∈ A
  | i :: w, x => x ∈ A ∧ D.near r x (D.moves i x) ∧ traceGood D r A w (D.moves i x)

private theorem measurable_traceEnd (w : List ℕ) : Measurable (D.traceEnd w) := by
  induction w with
  | nil => exact measurable_id
  | cons i w ih => exact ih.comp (D.measurable_moves i)

private theorem measurableSet_traceGood {A : Set X} (hA : MeasurableSet A)
    (r : ℕ) (w : List ℕ) : MeasurableSet {x | D.traceGood r A w x} := by
  induction w with
  | nil => exact hA
  | cons i w ih =>
    exact hA.inter (((D.borel r).preimage (measurable_id.prodMk (D.measurable_moves i))).inter
      (ih.preimage (D.measurable_moves i)))

private theorem traceGood_start {r : ℕ} {A : Set X} {w : List ℕ} {x : X}
    (h : D.traceGood r A w x) : x ∈ A := by
  cases w with
  | nil => exact h
  | cons => exact h.1

private theorem comp_of_traceGood {r : ℕ} {A : Set X} {w : List ℕ} {x : X}
    (h : D.traceGood r A w x) : D.comp r A x (D.traceEnd w x) := by
  induction w generalizing x with
  | nil => exact D.comp_refl h
  | cons i w ih =>
    exact D.comp_trans (D.comp_single h.1 (D.traceGood_start h.2.2) h.2.1) (ih h.2.2)

private theorem exists_trace_of_comp {r : ℕ} {A : Set X} {x y : X}
    (h : D.comp r A x y) :
    ∃ w : List ℕ, D.traceGood r A w x ∧ D.traceEnd w x = y := by
  rcases h with ⟨hx,h⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],hx,rfl⟩
  | head e h ih =>
    have hh : _ := e.2.1
    obtain ⟨w,hw,he⟩ := ih hh
    obtain ⟨i,hi⟩ := D.moves_cover e.2.2
    refine ⟨i::w,⟨e.1,?_,?_⟩,?_⟩
    · rw [hi]; exact e.2.2
    · rw [hi]; exact hw
    · simp only [traceEnd,hi]; exact he

theorem comp_iff_trace {r : ℕ} {A : Set X} {x y : X} :
    D.comp r A x y ↔ ∃ w : List ℕ, D.traceGood r A w x ∧ D.traceEnd w x = y := by
  refine ⟨D.exists_trace_of_comp,?_⟩
  rintro ⟨w,hw,rfl⟩
  exact D.comp_of_traceGood hw

theorem measurableSet_comp [MeasurableEq X]
    {A : Set X} (hA : MeasurableSet A) (r : ℕ) :
    MeasurableSet {p : X×X | D.comp r A p.1 p.2} := by
  have heq : {p : X×X | D.comp r A p.1 p.2} = ⋃ w : List ℕ,
      {p : X×X | D.traceGood r A w p.1 ∧ D.traceEnd w p.1 = p.2} := by
    ext p
    simp only [mem_setOf_eq,mem_iUnion, D.comp_iff_trace]
  rw [heq]
  exact MeasurableSet.iUnion fun w =>
    ((D.measurableSet_traceGood hA r w).preimage measurable_fst).inter
      (measurableSet_eq_fun ((D.measurable_traceEnd w).comp measurable_fst) measurable_snd)

/-- The points whose component inside A meets U. -/
def saturate (r : ℕ) (A U : Set X) : Set X :=
  {x | ∃ y ∈ U, D.comp r A x y}

theorem measurableSet_saturate {A U : Set X} (hA : MeasurableSet A)
    (hU : MeasurableSet U) (r : ℕ) : MeasurableSet (D.saturate r A U) := by
  have heq : D.saturate r A U = ⋃ w : List ℕ,
      {x | D.traceGood r A w x ∧ D.traceEnd w x ∈ U} := by
    ext x
    simp only [saturate,mem_setOf_eq,mem_iUnion,D.comp_iff_trace]
    constructor
    · rintro ⟨y,hy,w,hw,rfl⟩; exact ⟨w,hw,hy⟩
    · rintro ⟨w,hw,hy⟩; exact ⟨D.traceEnd w x,hy,w,hw,rfl⟩
  rw [heq]
  exact MeasurableSet.iUnion fun w =>
    (D.measurableSet_traceGood hA r w).inter (hU.preimage (D.measurable_traceEnd w))

end BorelNear

variable {X : Type*} [MeasurableSpace X]

/-- Finite Borel covers at every radius, with uniformly bounded components.
A measurable coloring is equivalent to such a cover by selecting its first set. -/
def BorelAsdimLE (D : BorelNear X) (b : ℕ) (A : Set X) : Prop :=
  ∀ r : ℕ, ∃ U : Fin (b+1) → Set X, ∃ R : ℕ,
    (∀ i, U i ⊆ A) ∧ (∀ i, MeasurableSet (U i)) ∧
    (∀ x ∈ A, ∃ i, x ∈ U i) ∧ ∀ i, D.boundComp (U i) r R

def HasCoreExhaustion (D : BorelNear X) : Prop :=
  ∃ b : ℕ, ∃ K : ℕ → Set X, Monotone K ∧ (∀ j, MeasurableSet (K j)) ∧
    (∀ x, ∃ j, x ∈ K j) ∧ ∀ j, BorelAsdimLE D b (K j)

end LocalHirschHyperfinite
