import MetabelianProof.RecursiveTrialLabels
import MetabelianProof.RecursiveInvariant
import Mathlib.Logic.Function.Basic

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

variable {X : Type*}

/-- Levels here are indexed from zero. Level zero takes equality as input,
and each higher level takes the permanently assigned outputs below it. -/
structure StageRows (X : Type*) (c : ℕ → ℕ) where
  out : (n : ℕ) → Fin (c (n + 1) + 1) → Row X
  car : (n : ℕ) → Fin (c n) → Row X

namespace StageRows

variable {c : ℕ → ℕ}

def input (s : StageRows X c) : (n : ℕ) → Fin (c n + 1) → Row X
  | 0, _ => Row.diagonal
  | n + 1, i => s.out n i

def positiveInput (s : StageRows X c) (n : ℕ) (i : Fin (c n)) : Row X :=
  s.input n i.succ

def fullyAssigned (s : StageRows X c) (n : ℕ) (x : X) : Prop :=
  ∀ i, (s.input n i).assigned x

def initialized : StageRows X c where
  out := fun _ _ => Row.empty
  car
    | 0, _ => Row.diagonal
    | _ + 1, _ => Row.empty

structure Invariant (s : StageRows X c) (B : ℕ → X → X → Prop) : Prop where
  dom : ∀ n j x, (s.car n j).assigned x ↔ (s.positiveInput n j).assigned x
  contains : ∀ n j, (s.positiveInput n j).rel ≤ (s.car n j).rel
  charge : ∀ n ⦃x y⦄, B n x y →
    countTrue (fun i => marked (s.out n i) x y) ≤
      countTrue (fun j => spent (s.positiveInput n j) (s.car n j) x y)

theorem initialized_invariant (B : ℕ → X → X → Prop) :
    (initialized (X := X) (c := c)).Invariant B := by
  constructor
  · intro n
    cases n <;> intros <;> rfl
  · intro n
    cases n <;> intro j <;> exact le_rfl
  · classical
    intro n x y _
    have hz : countTrue (fun i => marked ((initialized (X := X) (c := c)).out n i) x y) = 0 := by
      simp [countTrue, marked, initialized, Row.assigned, Row.empty]
    rw [hz]
    exact Nat.zero_le _

/-- The persistent changes made by a call of a given level. Higher carriers
can acquire fresh input classes only, so their assigned classes are frozen. -/
structure Progress (n : ℕ) (s s' : StageRows X c) : Prop where
  out_frozen : ∀ m i, (s.out m i).Frozen (s'.out m i)
  car_mono : ∀ m i, (s.car m i).rel ≤ (s'.car m i).rel
  above_frozen : ∀ m, n < m → ∀ i, (s.car m i).Frozen (s'.car m i)
  out_above_eq : ∀ m, n < m → s.out m = s'.out m

namespace Progress

theorem refl (n : ℕ) (s : StageRows X c) : Progress n s s :=
  ⟨fun _ _ => Row.Frozen.refl _, fun _ _ => le_rfl, fun _ _ _ => Row.Frozen.refl _,
    fun _ _ => rfl⟩

theorem trans {n : ℕ} {s s' s'' : StageRows X c}
    (h : Progress n s s') (h' : Progress n s' s'') : Progress n s s'' :=
  ⟨fun m i => (h.out_frozen m i).trans (h'.out_frozen m i),
    fun m i => (h.car_mono m i).trans (h'.car_mono m i),
    fun m hm i => (h.above_frozen m hm i).trans (h'.above_frozen m hm i),
    fun m hm => (h.out_above_eq m hm).trans (h'.out_above_eq m hm)⟩

theorem mono {n n' : ℕ} {s s' : StageRows X c}
    (h : Progress n s s') (hn : n ≤ n') : Progress n' s s' :=
  ⟨h.out_frozen, h.car_mono, fun _ hm => h.above_frozen _ (lt_of_le_of_lt hn hm),
    fun _ hm => h.out_above_eq _ (lt_of_le_of_lt hn hm)⟩

theorem input_frozen {n : ℕ} {s s' : StageRows X c}
    (h : Progress n s s') (m : ℕ) (i : Fin (c m + 1)) :
    (s.input m i).Frozen (s'.input m i) := by
  cases m with
  | zero => exact Row.Frozen.refl _
  | succ m => exact h.out_frozen m i

theorem fullyAssigned_mono {n : ℕ} {s s' : StageRows X c}
    (h : Progress n s s') (m : ℕ) {x : X} (hx : s.fullyAssigned m x) :
    s'.fullyAssigned m x :=
  fun i => (h.input_frozen m i).assigned_mono (hx i)

end Progress

/-- Do one trial and insert the new classes into the next level's carriers. -/
def trialStep (s : StageRows X c) (n : ℕ) {B : X → X → Prop}
    (T : Trial B (c n) (c (n + 1) + 1)) : StageRows X c where
  out := Function.update s.out n (fun i => (s.out n i).append (T.output i))
  car := Function.update (Function.update s.car n T.merged) (n + 1)
    (fun j => (s.car (n + 1) j).insertInput ((s.out n j.succ).append (T.output j.succ)))

variable {n m : ℕ} {B : X → X → Prop} (s : StageRows X c)
variable (T : Trial B (c n) (c (n + 1) + 1))

@[simp] theorem trialStep_out_eq (i : Fin (c (n + 1) + 1)) :
    (s.trialStep n T).out n i = (s.out n i).append (T.output i) := by
  simp [trialStep]

theorem trialStep_out_of_ne (h : m ≠ n) :
    (s.trialStep n T).out m = s.out m := by
  simp [trialStep, h]

@[simp] theorem trialStep_car_eq (j : Fin (c n)) :
    (s.trialStep n T).car n j = T.merged j := by
  simp [trialStep]

@[simp] theorem trialStep_car_succ (j : Fin (c (n + 1))) :
    (s.trialStep n T).car (n + 1) j =
      (s.car (n + 1) j).insertInput ((s.out n j.succ).append (T.output j.succ)) := by
  simp [trialStep]

theorem trialStep_car_of_ne (h : m ≠ n) (h' : m ≠ n + 1) :
    (s.trialStep n T).car m = s.car m := by
  simp [trialStep, h, h']

theorem input_trialStep_succ (j : Fin (c (n + 1) + 1)) :
    (s.trialStep n T).input (n + 1) j = (s.input (n + 1) j).append (T.output j) :=
  s.trialStep_out_eq T j

theorem input_trialStep_of_ne (h : m ≠ n + 1) :
    (s.trialStep n T).input m = s.input m := by
  cases m with
  | zero => rfl
  | succ m =>
    exact s.trialStep_out_of_ne T (fun hm => h (congrArg Nat.succ hm))

theorem trialStep_progress (hCar : T.carrier = s.car n) :
    Progress n s (s.trialStep n T) := by
  constructor
  · intro m i
    by_cases hm : m = n
    · subst m
      rw [s.trialStep_out_eq T]
      exact Row.frozen_append _ _
    · rw [s.trialStep_out_of_ne T hm]
      exact Row.Frozen.refl _
  · intro m j
    by_cases hm : m = n
    · subst m
      rw [s.trialStep_car_eq T, ← hCar]
      exact T.le_merged j
    · by_cases hm' : m = n + 1
      · subst m
        rw [s.trialStep_car_succ T]
        exact (Row.frozen_append _ _).1
      · rw [s.trialStep_car_of_ne T hm hm']
  · intro m hm j
    by_cases hm' : m = n + 1
    · subst m
      rw [s.trialStep_car_succ T]
      exact Row.frozen_append _ _
    · rw [s.trialStep_car_of_ne T hm.ne' hm']
      exact Row.Frozen.refl _
  · intro m hm
    exact (s.trialStep_out_of_ne T hm.ne').symm

variable {moves : ℕ → X → X → Prop}

theorem trialStep_domain (hs : s.Invariant moves) (hCar : T.carrier = s.car n) :
    ∀ m j x, ((s.trialStep n T).car m j).assigned x ↔
      ((s.trialStep n T).positiveInput m j).assigned x := by
  intro m j x
  by_cases hm : m = n
  · subst m
    rw [s.trialStep_car_eq T, T.merged_assigned, hCar]
    unfold positiveInput
    rw [s.input_trialStep_of_ne T (by omega)]
    exact hs.dom n j x
  · by_cases hm' : m = n + 1
    · subst m
      rw [s.trialStep_car_succ T]
      unfold positiveInput
      rw [s.input_trialStep_succ T]
      exact Row.insertInput_assigned_iff
        (oldInput := s.out n j.succ) (Row.frozen_append _ _) (hs.dom (n + 1) j) x
    · rw [s.trialStep_car_of_ne T hm hm']
      unfold positiveInput
      rw [s.input_trialStep_of_ne T hm']
      exact hs.dom m j x

theorem trialStep_contains (hs : s.Invariant moves) (hCar : T.carrier = s.car n) :
    ∀ m j, ((s.trialStep n T).positiveInput m j).rel ≤ ((s.trialStep n T).car m j).rel := by
  intro m j
  by_cases hm : m = n
  · subst m
    rw [s.trialStep_car_eq T]
    unfold positiveInput
    rw [s.input_trialStep_of_ne T (by omega)]
    have h₁ := hs.contains n j
    rw [← hCar] at h₁
    exact h₁.trans (T.le_merged j)
  · by_cases hm' : m = n + 1
    · subst m
      rw [s.trialStep_car_succ T]
      unfold positiveInput
      rw [s.input_trialStep_succ T]
      exact Row.insertInput_contains
        (oldInput := s.out n j.succ) (Row.frozen_append _ _) (hs.dom (n + 1) j)
        (hs.contains (n + 1) j)
    · rw [s.trialStep_car_of_ne T hm hm']
      unfold positiveInput
      rw [s.input_trialStep_of_ne T hm']
      exact hs.contains m j

/-- One local trial preserves the charge invariant at every level. -/
theorem trialStep_invariant (s : StageRows X c)
    (T : Trial (moves n) (c n) (c (n + 1) + 1))
    (hs : s.Invariant moves) (hCar : T.carrier = s.car n)
    (hB : ∀ x, moves n x x) (hSym : ∀ ⦃x y⦄, moves n x y → moves n y x) :
    (s.trialStep n T).Invariant moves := by
  refine ⟨s.trialStep_domain T hs hCar, s.trialStep_contains T hs hCar, ?_⟩
  intro m x y hxy
  by_cases hm : m = n
  · subst m
    have hn := trial_preserves_charge T (s.out n) (s.positiveInput n) hB hSym
      (fun j => hCar ▸ hs.contains n j) (fun j x => hCar ▸ hs.dom n j x) hxy
      (hCar ▸ hs.charge n hxy)
    have hout : (fun i => marked ((s.trialStep n T).out n i) x y) =
        (fun i => marked ((s.out n i).append (T.output i)) x y) := by
      funext i
      rw [s.trialStep_out_eq T]
    have hin : (fun j => spent ((s.trialStep n T).positiveInput n j)
        ((s.trialStep n T).car n j) x y) =
        (fun j => spent (s.positiveInput n j) (T.merged j) x y) := by
      funext j
      rw [s.trialStep_car_eq T]
      unfold positiveInput
      rw [s.input_trialStep_of_ne T (by omega)]
    rwa [hout, hin]
  · have hp := s.trialStep_progress T hCar
    rw [s.trialStep_out_of_ne T hm]
    exact (hs.charge m hxy).trans (countTrue_mono fun j =>
      spent_mono (hp.input_frozen m j.succ) (hp.car_mono m j))

end StageRows

end MetabelianHyperfinite.Recursive
