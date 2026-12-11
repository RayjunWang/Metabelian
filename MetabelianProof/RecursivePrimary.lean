import MetabelianProof.RecursiveFrame

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace MetabelianHyperfinite.Recursive

open Set

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)] [MulAction G X] [MeasurableSpace X]

theorem eventually_of_debt (d : ℕ → ℕ) (R : ℕ → Prop) (N : ℕ)
    (h : by classical exact ∀ n ≥ N, d (n + 1) + (if ¬ R n then 1 else 0) ≤ d n) :
    ∃ M, ∀ n ≥ M, R n := by
  classical
  let S := d '' Ici N
  have hS : S.Nonempty := ⟨d N, ⟨N, mem_Ici.mpr le_rfl, rfl⟩⟩
  obtain ⟨M, hM, hMin⟩ := csInf_mem hS
  change N ≤ M at hM
  have hMono : ∀ n ≥ M, d n ≤ d M := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (Nat.le_of_add_right_le (h i (hM.trans hi))).trans ih
  refine ⟨M, fun n hn => ?_⟩
  by_contra hR
  have hLow : d M ≤ d (n + 1) := by
    rw [hMin]
    exact csInf_le (OrderBot.bddBelow _) ⟨n + 1, mem_Ici.mpr (hM.trans (hn.trans n.le_succ)), rfl⟩
  have hStep := h n (hM.trans hn)
  rw [if_pos hR] at hStep
  have hUpper := hMono n hn
  omega

variable {c : ℕ → ℕ} (rows : ℕ → StageRows X c)

def totalPoints : Set X :=
  {x | ∀ n i, ∃ m, ((rows m).out n i).assigned x}

theorem measurableSet_totalPoints
    (hB : ∀ m n i, BorelRel ((rows m).out n i).rel) :
    MeasurableSet (totalPoints rows) := by
  have he : totalPoints rows = ⋂ n : ℕ, ⋂ i : Fin (c (n + 1) + 1),
      ⋃ m : ℕ, {x | ((rows m).out n i).assigned x} := by
    ext x
    simp only [totalPoints, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun i =>
    MeasurableSet.iUnion fun m => rowAssigned_borel (hB m n i)

variable (freeze : ∀ m n i, ((rows m).out n i).Frozen ((rows (m + 1)).out n i))

include freeze in
theorem frozen_at {m j : ℕ} (hmj : m ≤ j) (n : ℕ) (i : Fin (c (n + 1) + 1)) :
    ((rows m).out n i).Frozen ((rows j).out n i) := by
  induction j, hmj using Nat.le_induction with
  | base => exact Row.Frozen.refl _
  | succ j _ ih => exact ih.trans (freeze j n i)

/-- The final row consists of all classes that were permanently assigned. -/
def rowLimit (n : ℕ) (i : Fin (c (n + 1) + 1)) : Row X where
  rel x y := ∃ m, ((rows m).out n i).rel x y
  symm := by rintro x y ⟨m, hm⟩; exact ⟨m, ((rows m).out n i).symm hm⟩
  trans := by
    rintro x y z ⟨m, hm⟩ ⟨j, hj⟩
    exact ⟨max m j, ((rows (max m j)).out n i).trans
      ((frozen_at rows freeze (le_max_left m j) n i).1 _ _ hm)
      ((frozen_at rows freeze (le_max_right m j) n i).1 _ _ hj)⟩

theorem rowLimit_iff {n m : ℕ} {i : Fin (c (n + 1) + 1)} {x y : X}
    (hx : ((rows m).out n i).assigned x) :
    (rowLimit rows freeze n i).rel x y ↔ ((rows m).out n i).rel x y := by
  refine ⟨?_, fun h => ⟨m, h⟩⟩
  rintro ⟨j, hj⟩
  have hmax := (frozen_at rows freeze (le_max_right m j) n i).1 _ _ hj
  exact (frozen_at rows freeze (le_max_left m j) n i).2 hx hmax

include freeze in
theorem eventually_assigned {x : X} (hx : x ∈ totalPoints rows) (n : ℕ) :
    ∃ M, ∀ m ≥ M, ∀ i, ((rows m).out n i).assigned x := by
  classical
  have h (i : Fin (c (n + 1) + 1)) : ∃ m, ((rows m).out n i).assigned x := hx n i
  choose time hTime using h
  refine ⟨Finset.univ.sup time, fun m hm i => ?_⟩
  exact (frozen_at rows freeze
    ((Finset.le_sup (f := time) (Finset.mem_univ i)).trans hm) n i).assigned_mono (hTime i)

variable (L : ProperIntegerLength G) (Q : QuotientStages G A)
variable (E : ℕ → ℕ → Set G)
variable (annotation : ∀ m, (rows m).Annotated L (Q.height L (m + 1)) (E m))

/-- The row-zero classes, restricted to points where all final rows are total. -/
def limitCell (n : ℕ) : CellFamily G X where
  support := totalPoints rows
  rel := restrictRel (totalPoints rows) (rowLimit rows freeze n 0).rel
  measurable_support := measurableSet_totalPoints rows (fun m => (annotation m).out_borel)
  measurable_rel := (BorelRel.iUnion fun m => (annotation m).out_borel n 0).restrict
    (measurableSet_totalPoints rows (fun m => (annotation m).out_borel))
  endpoints_mem := fun ⦃_ _⦄ h => ⟨h.1, h.2.1⟩
  refl := fun ⦃_⦄ hx => ⟨hx, hx, hx n 0⟩
  symm := fun ⦃_ _⦄ h => ⟨h.2.1, h.1, (rowLimit rows freeze n 0).symm h.2.2⟩
  trans := fun ⦃_ _ _⦄ h k => ⟨h.1, k.2.1, (rowLimit rows freeze n 0).trans h.2.2 k.2.2⟩
  finite_class := by
    intro x
    by_cases hx : x ∈ totalPoints rows
    · obtain ⟨m, hm⟩ := hx n 0
      exact (((annotation m).out_labels n 0).finite_class x).subset
        (fun _ hz => (rowLimit_iff rows freeze hm).mp hz.2.2)
    · exact finite_empty.subset fun _ hz => (hx hz.1).elim
  within_orbit := by
    rintro x y ⟨_, _, m, hm⟩
    exact (orbitRel_iff_move x y).mp (((annotation m).out_labels n 0).withinOrbit x y hm)

theorem limit_charge (invariant : ∀ m, (rows m).Invariant (levelRel Q L))
    {x y : X} (hx : x ∈ totalPoints rows) {n : ℕ} (hxy : levelRel Q L (n + 1) x y) : by
    classical
    exact countTrue (fun i : Fin (c (n + 2)) => ¬ (rowLimit rows freeze (n + 1) i.succ).rel x y) +
      (if ¬ (rowLimit rows freeze (n + 1) 0).rel x y then 1 else 0) ≤
      countTrue (fun i : Fin (c (n + 1)) => ¬ (rowLimit rows freeze n i.succ).rel x y) := by
  classical
  obtain ⟨N, hN⟩ := eventually_assigned rows freeze hx n
  obtain ⟨M, hM⟩ := eventually_assigned rows freeze hx (n + 1)
  let t := max N M
  have hOut (i : Fin (c (n + 2) + 1)) :
      marked ((rows t).out (n + 1) i) x y ↔ ¬ (rowLimit rows freeze (n + 1) i).rel x y := by
    have ha := hM t (le_max_right N M) i
    exact ⟨fun hm hf => hm.2 ((rowLimit_iff rows freeze ha).mp hf),
      fun hf => ⟨Or.inl ha, fun hi => hf ((rowLimit_iff rows freeze ha).mpr hi)⟩⟩
  have hIn (i : Fin (c (n + 1))) :
      spent ((rows t).positiveInput (n + 1) i) ((rows t).car (n + 1) i) x y →
      ¬ (rowLimit rows freeze n i.succ).rel x y := by
    intro hs h
    exact hs.2.2.1 ((rowLimit_iff rows freeze (hN t (le_max_left N M) i.succ)).mp h)
  have hCount := (countTrue_mono fun i => (hOut i).mpr).trans
    (((invariant t).charge (n + 1) hxy).trans (countTrue_mono hIn))
  rw [countTrue_fin_succ] at hCount
  by_cases he : (rowLimit rows freeze (n + 1) 0).rel x y
  · simpa [Function.comp_def, he] using hCount
  · simpa [Function.comp_def, he, Nat.add_comm] using hCount

include annotation freeze in
theorem primaryExhaustion
    (invariant : ∀ m, (rows m).Invariant (levelRel Q L)) :
    MeasurableSet (totalPoints rows) ∧
      ∃ F : ℕ → CellFamily G X,
        (∀ n, (F n).support = totalPoints rows) ∧
        ∀ ⦃x y⦄, x ∈ totalPoints rows → y ∈ totalPoints rows →
          (MulAction.orbitRel G X).r x y → ∃ N, ∀ n ≥ N, (F n).rel x y := by
  classical
  refine ⟨measurableSet_totalPoints rows (fun m => (annotation m).out_borel),
    limitCell rows freeze L Q E annotation, fun _ => rfl, ?_⟩
  intro x y hx hy hxy
  obtain ⟨N, hN⟩ := eventually_levelRel Q L hxy
  let d (n : ℕ) := countTrue (fun i : Fin (c (n + 1)) => ¬ (rowLimit rows freeze n i.succ).rel x y)
  obtain ⟨M, hM⟩ := eventually_of_debt d (fun n => (rowLimit rows freeze (n + 1) 0).rel x y) N
    (fun n hn => limit_charge rows freeze L Q invariant hx (hN (n + 1) (hn.trans n.le_succ)))
  refine ⟨M + 1, fun n hn => ⟨hx, hy, ?_⟩⟩
  cases n with
  | zero => omega
  | succ n => exact hM n (Nat.le_of_succ_le_succ hn)

end MetabelianHyperfinite.Recursive
