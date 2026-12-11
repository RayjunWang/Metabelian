import MetabelianProof.CutNear
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

set_option autoImplicit false

namespace LocalHirschHyperfinite
open Set
open scoped Pointwise

/-- A path with its exact total integer cost. -/
inductive CostWalk {X : Type*} (step : ℕ → X → X → Prop) : X → X → ℕ → Prop
  | nil (x : X) : CostWalk step x x 0
  | cons {x y z : X} {a b : ℕ} :
      step a x y → CostWalk step y z b → CostWalk step x z (a+b)

namespace CostWalk
variable {X : Type*} {S T : ℕ → X → X → Prop}

theorem append {x y z : X} {a b : ℕ} (h : CostWalk S x y a) (k : CostWalk S y z b) :
    CostWalk S x z (a+b) := by
  induction h with
  | nil => simpa using k
  | cons e _ ih => rw [Nat.add_assoc]; exact .cons e (ih k)

theorem single {x y : X} {a : ℕ} (h : S a x y) : CostWalk S x y a := by
  simpa using (CostWalk.cons h (.nil y))

theorem reverse (hs : ∀ a x y, S a x y → S a y x)
    {x y : X} {a : ℕ} (h : CostWalk S x y a) : CostWalk S y x a := by
  induction h with
  | nil => exact .nil _
  | @cons x y z a b e h ih =>
    rw [Nat.add_comm]
    exact ih.append (single (hs a x y e))

theorem mono (hm : ∀ a x y, S a x y → T a x y)
    {x y : X} {a : ℕ} (h : CostWalk S x y a) : CostWalk T x y a := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (hm _ _ _ e) ih

theorem zero_eq (pos : ∀ {a x y}, S a x y → 0 < a)
    {x y : X} {a : ℕ} (h : CostWalk S x y a) (ha : a = 0) : x = y := by
  cases h with
  | nil => rfl
  | cons e _ => have := pos e; omega

section Measurable
variable [MeasurableSpace X] [MeasurableEq X]
variable (M : ℕ → X → X)

private def eval : List (ℕ × ℕ) → X → X
  | [], x => x
  | (_,i)::w, x => eval w (M i x)

private def valid (S : ℕ → X → X → Prop) : List (ℕ × ℕ) → X → Prop
  | [], _ => True
  | (a,i)::w, x => S a x (M i x) ∧ valid S w (M i x)

private def total : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a,_)::w => a + total w

private theorem measurable_eval (hM : ∀ i, Measurable (M i))
    (w : List (ℕ × ℕ)) : Measurable (eval M w) := by
  induction w with
  | nil => exact measurable_id
  | cons ai w ih => exact ih.comp (hM ai.2)

private theorem measurableSet_valid (hM : ∀ i, Measurable (M i))
    (hS : ∀ a, MeasurableSet {p : X×X | S a p.1 p.2})
    (w : List (ℕ × ℕ)) : MeasurableSet {x | valid M S w x} := by
  induction w with
  | nil =>
    change MeasurableSet {x : X | True}
    simp
  | cons ai w ih =>
    exact ((hS ai.1).preimage (measurable_id.prodMk (hM ai.2))).inter
      (ih.preimage (hM ai.2))

private theorem costWalk_of_valid {w : List (ℕ × ℕ)} {x : X} (h : valid M S w x) :
    CostWalk S x (eval M w x) (total w) := by
  induction w generalizing x with
  | nil => exact .nil _
  | cons ai w ih => exact .cons h.1 (ih h.2)

private theorem exists_valid (hmove : ∀ {a x y}, S a x y → ∃ i, M i x = y)
    {a : ℕ} {x y : X} (h : CostWalk S x y a) :
    ∃ w, valid M S w x ∧ eval M w x = y ∧ total w = a := by
  induction h with
  | nil => exact ⟨[],trivial,rfl,rfl⟩
  | @cons x y z a b e h ih =>
    obtain ⟨i,hi⟩ := hmove e
    obtain ⟨w,hw,hw1,hw2⟩ := ih
    refine ⟨(a,i) :: w,?_,?_,?_⟩
    · change S a x (M i x) ∧ valid M S w (M i x)
      rw [hi]; exact ⟨e,hw⟩
    · change eval M w (M i x) = z
      rwa [hi]
    · simpa only [total,hw2]

theorem measurableSet_le (hM : ∀ i, Measurable (M i))
    (hS : ∀ a, MeasurableSet {p : X×X | S a p.1 p.2})
    (hmove : ∀ {a x y}, S a x y → ∃ i, M i x = y) (r : ℕ) :
    MeasurableSet {p : X×X | ∃ a ≤ r, CostWalk S p.1 p.2 a} := by
  have heq : {p : X×X | ∃ a ≤ r, CostWalk S p.1 p.2 a} =
      ⋃ w : List (ℕ × ℕ), {p : X×X | total w ≤ r ∧
        (valid M S w p.1 ∧ eval M w p.1 = p.2)} := by
    ext p
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨a,ha,hp⟩
      obtain ⟨w,hw,he,ht⟩ := exists_valid M hmove hp
      exact ⟨w,ht.symm ▸ ha,hw,he⟩
    · rintro ⟨w,ha,hw,he⟩
      exact ⟨total w,ha,he ▸ costWalk_of_valid M hw⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro w
  by_cases h : total w ≤ r
  · have hset : {p : X×X | total w ≤ r ∧
        (valid M S w p.1 ∧ eval M w p.1 = p.2)} =
        {p : X×X | valid M S w p.1 ∧ eval M w p.1 = p.2} := by ext p; simp [h]
    rw [hset]
    exact ((measurableSet_valid M hM hS w).preimage measurable_fst).inter
      (measurableSet_eq_fun ((measurable_eval M hM w).comp measurable_fst) measurable_snd)
  · simp [h]

end Measurable

end CostWalk

section Group

variable {G X : Type*} [Group G] [MulAction G X]

/-- All displacements of words of length at most the specified integer. -/
noncomputable def wordBall (A : Finset G) : ℕ → Finset G
  | 0 => {1}
  | k+1 => by classical exact wordBall A k ∪ wordBall A k * A

theorem one_mem_wordBall (A : Finset G) (r : ℕ) : (1 : G) ∈ wordBall A r := by
  classical
  induction r with
  | zero => simp [wordBall]
  | succ n ih => exact Finset.mem_union_left _ ih

theorem wordBall_mono (A : Finset G) : Monotone (wordBall A) := by
  classical
  apply monotone_nat_of_le_succ
  intro n g hg
  exact Finset.mem_union_left _ hg

theorem wordBall_append_mem (A : Finset G) {r : ℕ} {h g : G}
    (hh : h ∈ wordBall A r) (hg : g ∈ A) : h*g ∈ wordBall A (r+1) := by
  classical
  exact Finset.mem_union_right _ (Finset.mul_mem_mul hh hg)

theorem CostWalk.exists_wordBall {S : ℕ → X → X → Prop} (A : Finset G)
    (hstep : ∀ {a x y}, S a x y → 0 < a ∧ ∃ g ∈ A, g • x = y)
    {x y : X} {a : ℕ} (p : CostWalk S x y a) :
    ∃ g ∈ wordBall A a, g • x = y := by
  induction p with
  | nil => exact ⟨1,one_mem_wordBall A 0,one_smul _ _⟩
  | @cons x y z a b h _ ih =>
    obtain ⟨ha,g,hg,hxy⟩ := hstep h
    obtain ⟨h,hh,hyz⟩ := ih
    exact ⟨h*g,wordBall_mono A (by omega) (wordBall_append_mem A hh hg),
      by rw [mul_smul,hxy,hyz]⟩

variable [MeasurableSpace X] [MeasurableEq X] [Countable G]

/-- Positive, Borel generator costs induce a proper extended orbit metric. -/
noncomputable def actionPathNear (A : Finset G) (S : ℕ → X → X → Prop)
    (hact : ∀ g : G, Measurable (fun x : X => g • x))
    (hstep : ∀ {a x y}, S a x y → 0 < a ∧ ∃ g ∈ A, g • x = y)
    (hsymm : ∀ a x y, S a x y → S a y x)
    (hborel : ∀ a, MeasurableSet {p : X×X | S a p.1 p.2}) : BorelNear X := by
  classical
  let g := Classical.choose (exists_surjective_nat G)
  have hg : Function.Surjective g := Classical.choose_spec (exists_surjective_nat G)
  let M : ℕ → X → X := fun i x => g i • x
  have hM (i : ℕ) : Measurable (M i) := hact (g i)
  have hmove {a : ℕ} {x y : X} (h : S a x y) : ∃ i, M i x = y := by
    obtain ⟨_,v,_,hv⟩ := hstep h
    obtain ⟨i,rfl⟩ := hg v
    exact ⟨i,hv⟩
  exact {
    near := fun r x y => ∃ a ≤ r, CostWalk S x y a
    refl := fun r x => ⟨0,Nat.zero_le r,.nil x⟩
    symm := by
      rintro r x y ⟨a,ha,h⟩
      exact ⟨a,ha,h.reverse hsymm⟩
    mono := by
      rintro r s hrs x y ⟨a,ha,h⟩
      exact ⟨a,ha.trans hrs,h⟩
    triangle := fun ⟨a,ha,h⟩ ⟨b,hb,k⟩ => ⟨a+b,Nat.add_le_add ha hb,h.append k⟩
    zero := fun ⟨a,ha,h⟩ => h.zero_eq (fun e => (hstep e).1) (Nat.eq_zero_of_le_zero ha)
    borel := CostWalk.measurableSet_le M hM hborel hmove
    moves := M
    measurable_moves := hM
    moves_cover := by
      rintro r x y ⟨a,ha,h⟩
      obtain ⟨v,_,hv⟩ := h.exists_wordBall A hstep
      obtain ⟨i,rfl⟩ := hg v
      exact ⟨i,hv⟩
    uniformly_finite := by
      intro r
      refine ⟨(wordBall A r).card,fun x => ⟨(wordBall A r).image (fun g => g • x),
        Finset.card_image_le,?_⟩⟩
      rintro y ⟨a,ha,h⟩
      obtain ⟨v,hv,rfl⟩ := h.exists_wordBall A hstep
      exact Finset.mem_image_of_mem _ (wordBall_mono A ha hv) }

end Group
end LocalHirschHyperfinite
