import MetabelianProof.RecursiveCombinatorics
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

variable {X : Type*}

/-- The number of indices having a specified property. -/
noncomputable def countTrue {I : Type*} [Fintype I] (P : I → Prop) : ℕ := by
  classical exact (Finset.univ.filter P).card

theorem countTrue_fin_succ {n : ℕ} (P : Fin (n + 1) → Prop) : by
    classical exact countTrue P = (if P 0 then 1 else 0) + countTrue (P ∘ Fin.succ) := by
  classical
  simp only [countTrue, Finset.card_filter, Fin.sum_univ_succ, Function.comp_def]

theorem countTrue_le_of_pick {I J : Type*} [Fintype I] [Fintype J]
    {P : I → Prop} {Q : J → Prop} {W : I → J → Prop}
    (hpick : ∀ i, P i → ∃ j, Q j ∧ W i j)
    (hsep : ∀ i i' j, W i j → W i' j → i = i') : countTrue P ≤ countTrue Q := by
  classical
  let f (i : {i : I // P i}) : {j : J // Q j} :=
    ⟨Classical.choose (hpick i.val i.property),
      (Classical.choose_spec (hpick i.val i.property)).1⟩
  have hf : Function.Injective f := by
    intro i i' h
    apply Subtype.ext
    have hi : W i.val (f i).val := (Classical.choose_spec (hpick i.val i.property)).2
    have hi' : W i'.val (f i').val := (Classical.choose_spec (hpick i'.val i'.property)).2
    rw [← h] at hi'
    exact hsep _ _ _ hi hi'
  simpa only [countTrue, Fintype.card_subtype] using Fintype.card_le_of_injective f hf

/-- The data of one trial, after selecting its first families. The relation
`seed j p z` says that `z` is eligible and is in the cell of `p` in family `j`. -/
structure Trial {X : Type*} (B : X → X → Prop) (c q : ℕ) where
  carrier : Fin c → Row X
  seed : Fin c → X → X → Prop
  coherent : ∀ j i, i ≤ q → Coherent (wave B (carrier j) (seed j) i)
  neighbor_assigned : ∀ j i, i < q → ∀ ⦃p x y⦄,
    wave B (carrier j) (seed j) i p x → B x y → (carrier j).assigned y

namespace Trial

variable {c q : ℕ} {B : X → X → Prop}

def W (T : Trial B c q) (j : Fin c) (i : ℕ) := wave B (T.carrier j) (T.seed j) i

def output (T : Trial B c q) (i : Fin q) : Row X :=
  priorityRow (fun j => T.W j i.val) (fun j => T.coherent j _ i.isLt.le)

def merged (T : Trial B c q) (j : Fin c) : Row X :=
  merge (T.carrier j) (T.W j q) (T.coherent j _ le_rfl)
    (fun ⦃_ _ _⦄ => wave_saturated B _ _)

theorem le_merged (T : Trial B c q) (j : Fin c) :
    (T.carrier j).rel ≤ (T.merged j).rel :=
  le_merge _ _ _ _

theorem merged_assigned (T : Trial B c q) (j : Fin c) (x : X) :
    (T.merged j).assigned x ↔ (T.carrier j).assigned x :=
  assigned_merge _ _ _ _ (fun ⦃_ _⦄ => wave_assigned B _ _) _

theorem covered_eventually (T : Trial B c q) (hB : ∀ x, B x x)
    {x : X} (hx : ∃ j p, T.W j 0 p x) (i : Fin q) :
    (T.output i).assigned x := by
  apply (priority_assigned_iff _ _ _).mpr
  obtain ⟨j, p, hp⟩ := hx
  exact ⟨j, p, wave_mono B _ _ hB (Nat.zero_le _) _ _ hp⟩

theorem assigned_pair_of_boundary (T : Trial B c q) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y) (j : Fin c) (i : Fin q)
    (h : boundary (T.W j i.val) x y) :
    (T.carrier j).assigned x ∧ (T.carrier j).assigned y := by
  obtain ⟨p, (⟨hx, _⟩ | ⟨hy, _⟩)⟩ := h
  · exact ⟨wave_assigned _ _ _ hx, T.neighbor_assigned j _ i.isLt hx hBxy⟩
  · exact ⟨T.neighbor_assigned j _ i.isLt hy (hSym hBxy), wave_assigned _ _ _ hy⟩

theorem not_related_of_boundary (T : Trial B c q) {x y : X}
    (j : Fin c) (i : Fin q) (h : boundary (T.W j i.val) x y) :
    ¬(T.carrier j).rel x y := by
  exact boundary_not_related (R := T.carrier j) (W := T.W j i.val)
    (by intro p v w hv hvw; exact wave_saturated B _ _ hv hvw) h

theorem together_after_boundary (T : Trial B c q)
    (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y) (j : Fin c) (i : Fin q) {d : ℕ}
    (hid : i.val < d) (h : boundary (T.W j i.val) x y) :
    ∃ p, T.W j d p x ∧ T.W j d p y := by
  obtain ⟨hA, hA'⟩ := T.assigned_pair_of_boundary hSym hBxy j i h
  have hle : i.val ≤ d := Nat.le_of_lt hid
  obtain ⟨p, (⟨hx, _⟩ | ⟨hy, _⟩)⟩ := h
  · exact ⟨p, wave_mono B _ _ hB hle _ _ hx,
      wave_mono B _ _ hB hid _ _ (wave_step B _ _ hx hBxy hA')⟩
  · exact ⟨p, wave_mono B _ _ hB hid _ _ (wave_step B _ _ hy (hSym hBxy) hA),
      wave_mono B _ _ hB hle _ _ hy⟩

theorem merged_pair_of_boundary (T : Trial B c q)
    (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y) (j : Fin c) (i : Fin q)
    (h : boundary (T.W j i.val) x y) : (T.merged j).rel x y :=
  Or.inr (T.together_after_boundary hB hSym hBxy j i i.isLt h)

theorem boundary_unique (T : Trial B c q)
    (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y) (j : Fin c) (i i' : Fin q)
    (h : boundary (T.W j i.val) x y) (h' : boundary (T.W j i'.val) x y) : i = i' := by
  rcases lt_trichotomy i.val i'.val with hh | hh | hh
  · obtain ⟨p, hx, hy⟩ := T.together_after_boundary hB hSym hBxy j i hh h
    exact (not_boundary_of_together (T.coherent j _ i'.isLt.le) hx hy h').elim
  · exact Fin.ext hh
  · obtain ⟨p, hx, hy⟩ := T.together_after_boundary hB hSym hBxy j i' hh h'
    exact (not_boundary_of_together (T.coherent j _ i.isLt.le) hx hy h).elim

/-- Count separations at all depths of a single trial. In the auxiliary
construction all points are totalized by singletons, and a covered pair
has the same separation status before and after that totalization. -/
theorem count_separated_outputs (T : Trial B c q)
    (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y)
    (hx : ∃ j p, T.W j 0 p x) :
    countTrue (fun i => ¬(T.output i).rel x y) ≤
      countTrue (fun j => ¬(T.carrier j).rel x y) := by
  apply countTrue_le_of_pick (W := fun i j => boundary (T.W j i.val) x y)
  · intro i hi
    obtain ⟨j, hj⟩ := boundary_of_assigned_split
      (fun j => T.coherent j _ i.isLt.le) (Or.inl (T.covered_eventually hB hx i)) hi
    exact ⟨j, T.not_related_of_boundary j i hj, hj⟩
  · exact fun i i' j => T.boundary_unique hB hSym hBxy j i i'

end Trial

/-- The successive trials at one fixed level. The input rows may gain
new, disjoint classes between trials, and the carriers may keep merging. -/
structure TrialHistory {X : Type*} (B : X → X → Prop) (c q : ℕ) where
  trial : ℕ → Trial B c q
  input : ℕ → Fin c → Row X
  input_frozen : ∀ t j, (input t j).Frozen (input (t + 1) j)
  carrier_domain : ∀ t j x, ((trial t).carrier j).assigned x ↔ (input t j).assigned x
  carrier_contains : ∀ t j, (input t j).rel ≤ ((trial t).carrier j).rel
  merges_persist : ∀ t j, ((trial t).merged j).rel ≤ ((trial (t + 1)).carrier j).rel

namespace TrialHistory

variable {c q : ℕ} {B : X → X → Prop} (H : TrialHistory B c q)

def rows (hist : TrialHistory B c q) (i : Fin q) : ℕ → Row X
  | 0 => Row.empty
  | t + 1 => (rows hist i t).append ((hist.trial t).output i)

def out (i : Fin q) (x y : X) : Prop := ∃ t : ℕ, (H.rows i t).rel x y

def inRel (j : Fin c) (x y : X) : Prop := ∃ t : ℕ, (H.input t j).rel x y

theorem input_frozen_le {s t : ℕ} (h : s ≤ t) (j : Fin c) :
    (H.input s j).Frozen (H.input t j) := by
  induction h with
  | refl => exact Row.Frozen.refl _
  | @step t _ ih => exact ih.trans (H.input_frozen t j)

theorem carrier_mono {s t : ℕ} (h : s ≤ t) (j : Fin c) :
    ((H.trial s).carrier j).rel ≤ ((H.trial t).carrier j).rel := by
  induction h with
  | refl => exact le_rfl
  | @step t _ ih => exact ih.trans (((H.trial t).le_merged j).trans (H.merges_persist t j))

theorem rows_frozen_le {s t : ℕ} (h : s ≤ t) (i : Fin q) :
    (H.rows i s).Frozen (H.rows i t) := by
  induction h with
  | refl => exact Row.Frozen.refl _
  | step _ ih => exact ih.trans (Row.frozen_append _ _)

theorem trial_boundary_of_out_split {x y : X} (i : Fin q)
    (hAssigned : H.out i x x ∨ H.out i y y) (hSplit : ¬H.out i x y) :
    ∃ t j, boundary ((H.trial t).W j i.val) x y := by
  classical
  have h : ∃ n : ℕ, (H.rows i n).assigned x ∨ (H.rows i n).assigned y := by
    rcases hAssigned with ⟨n, hx⟩ | ⟨n, hy⟩
    · exact ⟨n, Or.inl hx⟩
    · exact ⟨n, Or.inr hy⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find h) (by
    intro he
    have hs := Nat.find_spec h
    rw [he] at hs
    exact hs.elim id id)
  have hFirst := Nat.find_spec h
  rw [ht] at hFirst
  have hPrev := Nat.find_min h (show t < Nat.find h by omega)
  have hnX : ¬(H.rows i t).assigned x := fun hx => hPrev (Or.inl hx)
  have hnY : ¬(H.rows i t).assigned y := fun hy => hPrev (Or.inr hy)
  have hNew : ((H.trial t).output i).assigned x ∨ ((H.trial t).output i).assigned y := by
    rcases hFirst with hx | hy
    · exact Or.inl (((H.rows i t).assigned_append ((H.trial t).output i) x).mp hx
        |>.resolve_left hnX)
    · exact Or.inr (((H.rows i t).assigned_append ((H.trial t).output i) y).mp hy
        |>.resolve_left hnY)
  have hNewSplit : ¬((H.trial t).output i).rel x y := fun hxy =>
    hSplit ⟨t + 1, Or.inr ⟨hnX, hnY, hxy⟩⟩
  obtain ⟨j, hj⟩ := boundary_of_assigned_split (fun j => (H.trial t).coherent j _
    i.isLt.le) hNew hNewSplit
  exact ⟨t, j, hj⟩

theorem inRel_split_of_boundary (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y) (t : ℕ) (j : Fin c) (i : Fin q)
    (h : boundary ((H.trial t).W j i.val) x y) : ¬H.inRel j x y := by
  intro hx
  obtain ⟨s, hs⟩ := hx
  have hAssigned := ((H.carrier_domain t j x).mp
    ((H.trial t).assigned_pair_of_boundary hSym hBxy j i h).1)
  have hRel : (H.input t j).rel x y := by
    rcases le_total s t with hst | hts
    · exact (H.input_frozen_le hst j).1 x y hs
    · exact (H.input_frozen_le hts j).2 hAssigned hs
  exact (H.trial t).not_related_of_boundary j i h (H.carrier_contains t j x y hRel)

theorem boundary_time_unique (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y) (s t : ℕ) (j : Fin c) (i i' : Fin q)
    (h : boundary ((H.trial s).W j i.val) x y)
    (h' : boundary ((H.trial t).W j i'.val) x y) : i = i' := by
  rcases lt_trichotomy s t with hst | hst | hst
  · have hm := (H.trial s).merged_pair_of_boundary hB hSym hBxy j i h
    have hp := H.merges_persist s j x y hm
    exact ((H.trial t).not_related_of_boundary j i' h'
      (H.carrier_mono hst j x y hp)).elim
  · subst t
    exact (H.trial s).boundary_unique hB hSym hBxy j i i' h h'
  · have hm := (H.trial t).merged_pair_of_boundary hB hSym hBxy j i' h'
    have hp := H.merges_persist t j x y hm
    exact ((H.trial s).not_related_of_boundary j i h
      (H.carrier_mono hst j x y hp)).elim

/-- The charging inequality for permanently assigned output rows. -/
theorem count_separated (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {x y : X} (hBxy : B x y)
    (hAssigned : ∀ i, H.out i x x ∨ H.out i y y) :
    countTrue (fun i => ¬H.out i x y) ≤ countTrue (fun j => ¬H.inRel j x y) := by
  apply countTrue_le_of_pick (W := fun i j => ∃ t,
    boundary ((H.trial t).W j i.val) x y)
  · intro i hi
    obtain ⟨t, j, h⟩ := H.trial_boundary_of_out_split i (hAssigned i) hi
    exact ⟨j, H.inRel_split_of_boundary hSym hBxy t j i h, t, h⟩
  · rintro i i' j ⟨s, hs⟩ ⟨t, ht⟩
    exact H.boundary_time_unique hB hSym hBxy s t j i i' hs ht

end TrialHistory
end MetabelianHyperfinite.Recursive
