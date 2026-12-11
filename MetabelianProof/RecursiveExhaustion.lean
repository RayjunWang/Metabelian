import MetabelianProof.RecursivePrimary
import MetabelianProof.RecursiveBlocks

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace MetabelianHyperfinite.Recursive

open Set

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)] [MulAction G X]
  [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

/-- The permanent rows and the auxiliary rows give the two pointwise
exhaustions associated with the two-scale cover bound. -/
theorem twoExhaustions (Q : QuotientStages G A) (L : ProperIntegerLength G)
    {firstCount : ℕ → ℕ} (cover : StageCoverBound G X A Q L firstCount) :
    ∃ U : Set X, MeasurableSet U ∧ ∃ E F : ℕ → CellFamily G X,
      (∀ n, (E n).support = U) ∧ (∀ n, (F n).support = univ) ∧
      (∀ ⦃x y⦄, x ∈ U → y ∈ U → (MulAction.orbitRel G X).r x y →
        ∃ N, ∀ n ≥ N, (E n).rel x y) ∧
      (∀ ⦃x y⦄, x ∉ U → y ∉ U → (MulAction.orbitRel G X).r x y →
        ∃ N, ∀ n ≥ N, (F n).rel x y) := by
  classical
  let rows (m : ℕ) := (blockInput Q L cover m).rows
  let U := totalPoints rows
  let P (m : ℕ) := planning Q L cover m
  let input (m : ℕ) := blockInput Q L cover m
  let exec (m : ℕ) := blockExecution Q L cover m
  have hNext (m : ℕ) : (exec m).next = input (m + 1) := blockExecution_next Q L cover m
  have hFreeze (m n : ℕ) (i : Fin (counts firstCount (n + 1) + 1)) :
      ((rows m).out n i).Frozen ((rows (m + 1)).out n i) := by
    have hP := (exec m).progress.out_frozen n i
    rw [hNext m] at hP
    exact hP
  obtain ⟨hU, E, hE, hCover⟩ := primaryExhaustion rows hFreeze L Q
    (fun m => (P m).env.label) (fun m => (input m).annotated) (fun m => (input m).invariant)
  refine ⟨U, hU, E, fun m => (exec m).zero, hE, fun m => (exec m).zero_total, hCover, ?_⟩
  intro x y hx _ hxy
  have hFail : ∃ n i, ∀ m, ¬ ((rows m).out n i).assigned x := by
    change ¬ ∀ n i, ∃ m, ((rows m).out n i).assigned x at hx
    push Not at hx
    exact hx
  obtain ⟨n, i, hFail⟩ := hFail
  obtain ⟨Ng, hNg⟩ := eventually_goodOrigin Q L n x
  obtain ⟨Ne, hNe⟩ := eventually_levelRel Q L hxy
  let N := max n (max Ng Ne)
  let d (m : ℕ) := countTrue (fun j => ¬ ((input m).aux j).rel x y)
  apply eventually_of_debt d (fun m => (exec m).zero.rel x y) N
  intro m hm
  have hnm := (le_max_left n (max Ng Ne)).trans hm
  have hg := hNg m ((le_max_left Ng Ne).trans ((le_max_right n (max Ng Ne)).trans hm))
  have he := hNe m ((le_max_right Ng Ne).trans ((le_max_right n (max Ng Ne)).trans hm))
  have ha := (exec m).coverage n hnm x hg
  have hReply : Covered (exec m).reply x := by
    rcases ha with hDone | hReply
    · have hApp := hDone i
      rw [hNext m] at hApp
      exact (hFail (m + 1) hApp).elim
    · exact hReply
  have hCharge := (exec m).charge he (Or.inl hReply)
  rw [hNext m] at hCharge
  by_cases hz : (exec m).zero.rel x y
  · simpa [d, hz] using hCharge
  · simpa [d, hz] using hCharge

end MetabelianHyperfinite.Recursive
