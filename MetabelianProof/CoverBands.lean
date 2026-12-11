import MetabelianProof.CoreStageBorel

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set

/-- Height cutoffs leaving a gap between different bands of the same parity. -/
def bandCutoff (p s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => bandCutoff p s i + 2 * max (p (bandCutoff p s i)) (s (bandCutoff p s i)) + 1

namespace HeightBands

variable (p s : ℕ → ℕ)

theorem cutoff_strictMono : StrictMono (bandCutoff p s) :=
  strictMono_nat_of_lt_succ fun i => by rw [bandCutoff]; omega

theorem le_cutoff (i : ℕ) : i ≤ bandCutoff p s i := by
  induction i with
  | zero => simp [bandCutoff]
  | succ i hi => rw [bandCutoff]; omega

private theorem exists_cutoff (t : ℕ) : ∃ i, t < bandCutoff p s (i+1) :=
  ⟨t,(Nat.lt_succ_self _).trans_le (le_cutoff p s _)⟩

noncomputable def index (t : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_cutoff p s t)

theorem index_lt (t : ℕ) : t < bandCutoff p s (index p s t + 1) := by
  classical
  exact Nat.find_spec (exists_cutoff p s t)

theorem cutoff_le_index (t : ℕ) : bandCutoff p s (index p s t) ≤ t := by
  classical
  cases hi : index p s t with
  | zero => simp [bandCutoff]
  | succ j =>
    exact Nat.le_of_not_gt (Nat.find_min (exists_cutoff p s t) (by
      change j < index p s t
      omega))

theorem index_le (t : ℕ) : index p s t ≤ t :=
  (le_cutoff p s _).trans (cutoff_le_index p s t)

theorem index_eq_iff (t i : ℕ) :
    index p s t = i ↔ bandCutoff p s i ≤ t ∧ t < bandCutoff p s (i+1) := by
  constructor
  · rintro rfl
    exact ⟨cutoff_le_index p s t,index_lt p s t⟩
  · rintro ⟨hL,hU⟩
    rcases lt_trichotomy (index p s t) i with h | h | h
    · exact ((index_lt p s t).not_ge ((cutoff_strictMono p s).monotone h |>.trans hL)).elim
    · exact h
    · exact (hU.not_ge ((cutoff_strictMono p s).monotone h |>.trans (cutoff_le_index p s t))).elim

theorem gap (h : ℕ → ℕ → Prop) (hh : ∀ ⦃u v⦄, h u v → h v u)
    (hmove : ∀ ⦃u v⦄, h u v → v ≤ u + 2*max (p u) (s u))
    (hp : Monotone p) (hs : Monotone s) {u v : ℕ} (huv : h u v)
    (hPar : index p s u % 2 = index p s v % 2) : index p s u = index p s v := by
  have advance {a b : ℕ} (hab : h a b) : index p s b ≤ index p s a + 1 := by
    have hle := (index_lt p s a).le
    have hb := hmove hab
    have hb' := Nat.mul_le_mul_left 2 (max_le_max (hp hle) (hs hle))
    have ht : b < bandCutoff p s (index p s a + 1 + 1) := by rw [bandCutoff]; omega
    by_contra! hn
    exact ht.not_ge (((cutoff_strictMono p s).monotone hn).trans (cutoff_le_index p s b))
  have h₁ := advance huv
  have h₂ := advance (hh huv)
  omega

variable {X : Type*} [MeasurableSpace X]

theorem measurable_index {h : X → ℕ} (hh : Measurable h) :
    Measurable (fun x => index p s (h x)) :=
  (measurable_of_countable (index p s)).comp hh

end HeightBands

namespace CellFamily

variable {G X I : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [Countable I]

/-- Take the disjoint union of a countable collection of partial partitions. -/
def stack (F : I → CellFamily G X) (hDis : ∀ ⦃i j⦄, ((F i).support ∩ (F j).support).Nonempty → i = j) :
    CellFamily G X where
  support := ⋃ i, (F i).support
  rel := fun x y => ∃ i, (F i).rel x y
  measurable_support := MeasurableSet.iUnion fun i => (F i).measurable_support
  measurable_rel := BorelRel.iUnion fun i => (F i).measurable_rel
  endpoints_mem := by
    rintro x y ⟨i,hxy⟩
    obtain ⟨hx,hy⟩ := (F i).endpoints_mem hxy
    exact ⟨mem_iUnion.mpr ⟨i,hx⟩,mem_iUnion.mpr ⟨i,hy⟩⟩
  refl := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨i,(F i).refl hi⟩
  symm := by rintro x y ⟨i,hxy⟩; exact ⟨i,(F i).symm hxy⟩
  trans := by
    rintro x y z ⟨i,hxy⟩ ⟨j,hyz⟩
    obtain rfl : i = j := hDis ⟨y,(F i).endpoints_mem hxy |>.2,(F j).endpoints_mem hyz |>.1⟩
    exact ⟨i,(F i).trans hxy hyz⟩
  finite_class := by
    classical
    intro x
    by_cases hx : ∃ i, x ∈ (F i).support
    · obtain ⟨i,hi⟩ := hx
      refine ((F i).finite_class x).subset ?_
      rintro y ⟨j,hxy⟩
      obtain rfl : j = i := hDis ⟨x,(F j).endpoints_mem hxy |>.1,hi⟩
      exact hxy
    · apply finite_empty.subset
      rintro y ⟨i,hxy⟩
      exact (hx ⟨i,(F i).endpoints_mem hxy |>.1⟩).elim
  within_orbit := by rintro x y ⟨i,hxy⟩; exact (F i).within_orbit hxy

def empty : CellFamily G X where
  support := ∅
  rel := fun _ _ => False
  measurable_support := MeasurableSet.empty
  measurable_rel := MeasurableSet.empty
  endpoints_mem := by intro _ _ h; exact h.elim
  refl := by intro _ h; exact h.elim
  symm := by intro _ _ h; exact h.elim
  trans := by intro _ _ _ h; exact h.elim
  finite_class := fun _ => finite_empty
  within_orbit := by intro _ _ h; exact h.elim

theorem separated_stack {T : X → X → Prop} (F : I → CellFamily G X)
    (hDis : ∀ ⦃i j⦄, ((F i).support ∩ (F j).support).Nonempty → i = j)
    (hNoCross : ∀ ⦃i j x y⦄, x ∈ (F i).support → y ∈ (F j).support → T x y → i = j)
    (hSep : ∀ i, (F i).Separated T) : (stack F hDis).Separated T := by
  intro x y hx hy hxy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  obtain rfl : i = j := hNoCross hi hj hxy
  exact ⟨i,hSep i hi hj hxy⟩

/-- Each endpoint's height bounds the two natural-number indices of its piece.
A finite maximum then controls labels in the union. -/
theorem boundedLabels_stack (L : ProperIntegerLength G) (h : X → ℕ) (C : Set G)
    (F : ℕ × ℕ → CellFamily G X)
    (hDis : ∀ ⦃i j⦄, ((F i).support ∩ (F j).support).Nonempty → i = j)
    (hIndex : ∀ i x, x ∈ (F i).support → max i.1 i.2 ≤ h x)
    (hL : ∀ i, HasBoundedLabels L h C (F i).rel) : HasBoundedLabels L h C (stack F hDis).rel := by
  classical
  choose b hb hLabels using hL
  let B (t : ℕ) := ((Finset.range (t+1)).product (Finset.range (t+1))).sup (fun i => b i t)
  have hB (i : ℕ × ℕ) (t : ℕ) (hi : max i.1 i.2 ≤ t) : b i t ≤ B t := by
    apply Finset.le_sup (f := fun i => b i t)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left _ _).trans hi)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_right _ _).trans hi))⟩
  refine ⟨B, ?_, ?_⟩
  · intro u v huv
    apply Finset.sup_le
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hi
    exact (hb i huv).trans (hB i v ((max_le (Nat.le_of_lt_succ (Finset.mem_range.mp h₁))
      (Nat.le_of_lt_succ (Finset.mem_range.mp h₂))).trans huv))
  · rintro x y ⟨i,hxy⟩
    obtain ⟨hx,hy⟩ := (F i).endpoints_mem hxy
    obtain ⟨⟨g,hg,hgx,hgL⟩,⟨f,hf,hfy,hfL⟩⟩ := hLabels i hxy
    exact ⟨⟨g,hg,hgx,hgL.trans (hB i _ (hIndex i x hx))⟩,
      ⟨f,hf,hfy,hfL.trans (hB i _ (hIndex i y hy))⟩⟩

end CellFamily
end MetabelianHyperfinite
