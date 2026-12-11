import MetabelianProof.RecursivePull

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

open Set

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
variable {c : ℕ → ℕ}

namespace StageRows

/-- The Borel and geometric bounds on the rows at the current stage. -/
structure Annotated (s : StageRows X c) (L : ProperIntegerLength G) (h : X → ℕ)
    (E : ℕ → Set G) : Prop where
  out_borel : ∀ n i, BorelRel (s.out n i).rel
  car_borel : ∀ n j, BorelRel (s.car n j).rel
  out_labels : ∀ n i, HasBoundedLabels L h (E n) (s.out n i).rel
  car_labels : ∀ n j, HasBoundedLabels L h (E n) (s.car n j).rel

variable {L : ProperIntegerLength G} {h h' : X → ℕ} {E E' : ℕ → Set G}
    {s : StageRows X c}

theorem Annotated.mono (hs : s.Annotated L h E) (he : E ≤ E') :
    s.Annotated L h E' :=
  ⟨hs.out_borel, hs.car_borel, fun n j => (hs.out_labels n j).mono_labels (he n),
    fun n j => (hs.car_labels n j).mono_labels (he n)⟩

theorem Annotated.mono_height (hs : s.Annotated L h E) (hh : h ≤ h') :
    s.Annotated L h' E :=
  ⟨hs.out_borel, hs.car_borel, fun n j => (hs.out_labels n j).mono_height hh,
    fun n j => (hs.car_labels n j).mono_height hh⟩

theorem initialized_annotated [MeasurableEq X] (L : ProperIntegerLength G) (h : X → ℕ)
    (E : ℕ → Set G) (h₁ : ∀ n, 1 ∈ E n) :
    (initialized (X := X) (c := c)).Annotated L h E := by
  have hEmptyB : BorelRel (fun _ _ : X => False) := MeasurableSet.empty
  have hEmptyL (n : ℕ) : HasBoundedLabels L h (E n) (fun _ _ : X => False) :=
    ⟨id, monotone_id, by intro _ _ hf; exact hf.elim⟩
  refine ⟨fun _ _ => hEmptyB, ?_, fun n _ => hEmptyL n, ?_⟩
  · intro n j
    cases n with
    | zero => exact measurableSet_eq_fun measurable_fst measurable_snd
    | succ _ => exact hEmptyB
  · intro n j
    cases n with
    | zero => exact boundedLabels_eq L h (E 0) (h₁ 0)
    | succ n => exact hEmptyL (n + 1)

theorem Annotated.input_borel [MeasurableEq X] (hs : s.Annotated L h E)
    (n : ℕ) (i : Fin (c n + 1)) : BorelRel (s.input n i).rel := by
  cases n with
  | zero => exact measurableSet_eq_fun measurable_fst measurable_snd
  | succ n => exact hs.out_borel n i

theorem Annotated.fullyAssigned_borel [MeasurableEq X] (hs : s.Annotated L h E)
    (n : ℕ) : MeasurableSet {x | s.fullyAssigned n x} := by
  rw [show {x | s.fullyAssigned n x} = ⋂ i : Fin (c n + 1), {x | (s.input n i).assigned x}
    by ext x; simp [fullyAssigned]]
  exact MeasurableSet.iInter fun i => rowAssigned_borel (hs.input_borel n i)

/-- The points passing a test after a child has completed its call. -/
def passing {X : Type*} (s : StageRows X c) (n : ℕ) (T : X → X → Prop) : Set X :=
  {x | ∀ ⦃y⦄, T x y → s.fullyAssigned n y}

theorem Annotated.passing_borel [Countable G] [MeasurableConstSMul G X] [MeasurableEq X]
    (hs : s.Annotated L h E) (n : ℕ) {T : X → X → Prop} (hT : BorelRel T)
    (hOrbit : T ≤ (MulAction.orbitRel G X).r) : MeasurableSet (s.passing n T) := by
  classical
  have he : s.passing n T =
      (RelImage (fun x y => T y x) {y | ¬s.fullyAssigned n y})ᶜ := by
    ext x
    simp only [passing, RelImage, mem_ofPred_eq, mem_compl_iff]
    constructor
    · rintro hp ⟨y, hn, hxy⟩
      exact hn (hp hxy)
    · intro hn y hxy
      by_contra h
      exact hn ⟨y, h, hxy⟩
  rw [he]
  exact (measurableSet_relImage hT.inv
    (fun x y hxy => (MulAction.orbitRel G X).iseqv.symm (hOrbit y x hxy))
    (hs.fullyAssigned_borel n).compl).compl

omit [MeasurableSpace X] in
theorem Progress.hop_agrees_at {B : ℕ → X → X → Prop} {a b : ℕ}
    {s' : StageRows X c} (hprogress : Progress a s s') (hab : a < b)
    (hinv : s.Invariant B) {x : X} (hx : s.fullyAssigned b x) (y : X) :
    hop (B b) (s.car b) x y ↔ hop (B b) (s'.car b) x y := by
  constructor
  · rintro (hB | ⟨j, hj⟩)
    · exact Or.inl hB
    · exact Or.inr ⟨j, hprogress.car_mono b j x y hj⟩
  · rintro (hB | ⟨j, hj⟩)
    · exact Or.inl hB
    · exact Or.inr ⟨j, (hprogress.above_frozen b hab j).2 ((hinv.dom b j x).mpr (hx j.succ)) hj⟩

theorem trialStep_annotated (s : StageRows X c) {B : X → X → Prop} {n : ℕ}
    (T : Trial B (c n) (c (n + 1) + 1))
    (hs : s.Annotated L h E) (he : E ≤ E') (hE' : Monotone E')
    (hOutB : ∀ i, BorelRel (T.output i).rel) (hCarB : ∀ j, BorelRel (T.merged j).rel)
    (hOutL : ∀ i, HasBoundedLabels L h (E' n) (T.output i).rel)
    (hCarL : ∀ j, HasBoundedLabels L h (E' n) (T.merged j).rel) :
    (s.trialStep n T).Annotated L h E' := by
  have hs' := hs.mono he
  have hOut : ∀ i, HasBoundedLabels L h (E' n) ((s.out n i).append (T.output i)).rel :=
    fun i => (boundedLabels_append L h (hs'.out_labels n i) (hOutL i)).mono_labels (by simp)
  constructor
  · intro m i
    by_cases hm : m = n
    · subst m
      rw [s.trialStep_out_eq T]
      exact append_borel (hs.out_borel n i) (hOutB i)
    · rw [s.trialStep_out_of_ne T hm]
      exact hs.out_borel m i
  · intro m j
    by_cases hm : m = n
    · subst m
      rw [s.trialStep_car_eq T]
      exact hCarB j
    · by_cases hms : m = n + 1
      · subst m
        rw [s.trialStep_car_succ T]
        exact append_borel (hs.car_borel _ _) (append_borel (hs.out_borel _ _) (hOutB _))
      · rw [s.trialStep_car_of_ne T hm hms]
        exact hs.car_borel _ _
  · intro m i
    by_cases hm : m = n
    · subst m
      rw [s.trialStep_out_eq T]
      exact hOut i
    · rw [s.trialStep_out_of_ne T hm]
      exact hs'.out_labels _ _
  · intro m j
    by_cases hm : m = n
    · subst m
      rw [s.trialStep_car_eq T]
      exact hCarL j
    · by_cases hms : m = n + 1
      · subst m
        rw [s.trialStep_car_succ T]
        exact (boundedLabels_append L h (hs'.car_labels _ _)
          ((hOut j.succ).mono_labels (hE' (Nat.le_succ n)))).mono_labels (by simp)
      · rw [s.trialStep_car_of_ne T hm hms]
        exact hs'.car_labels _ _

end StageRows
end MetabelianHyperfinite.Recursive
