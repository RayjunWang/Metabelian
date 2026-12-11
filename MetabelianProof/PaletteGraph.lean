/- Adapted from the checked local Hirsch hyperfiniteness development. -/
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

open Set

namespace LocalHirschHyperfinite
namespace FiniteNeighborColoring

variable {X : Type*} {d : ℕ}

/-- The finite maps list the oriented neighbors. Fixed points are ignored. -/
def Proper {C : Type*} (edge : Fin d → X → X) (c : X → C) : Prop :=
  ∀ i x, edge i x ≠ x → c x ≠ c (edge i x)

def Symmetric (edge : Fin d → X → X) : Prop :=
  ∀ i x, edge i x ≠ x → ∃ j, edge j (edge i x) = x

private theorem exists_freshColor (colors : Fin d → Fin (d+1)) :
    ∃ i : Fin (d+1), ∀ j, i ≠ colors j := by
  classical
  let used := Finset.univ.image colors
  have h : ∃ i : Fin (d+1), i ∉ used := by
    by_contra! hc
    have hsub : Finset.univ ⊆ used := fun i _ => hc i
    have hcard : (Finset.univ : Finset (Fin (d+1))).card ≤
        (Finset.univ : Finset (Fin d)).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    simp at hcard
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun j hEq => hi (hEq.symm ▸ Finset.mem_image_of_mem colors (Finset.mem_univ j))⟩

noncomputable def freshColor (colors : Fin d → Fin (d+1)) : Fin (d+1) :=
  (exists_freshColor colors).choose

theorem freshColor_ne (colors : Fin d → Fin (d+1)) (j : Fin d) :
    freshColor colors ≠ colors j := by
  exact (exists_freshColor colors).choose_spec j

/-- Give a vertex its permanent color when its seed color is reached. -/
noncomputable def greedyState (edge : Fin d → X → X) (seed : X → ℕ) :
    ℕ → X → Fin (d+1)
  | 0, _ => 0
  | n+1, x => if seed x = n then
      freshColor (fun i => greedyState edge seed n (edge i x))
    else greedyState edge seed n x

noncomputable def greedyColor (edge : Fin d → X → X) (seed : X → ℕ) (x : X) : Fin (d+1) :=
  greedyState edge seed (seed x + 1) x

theorem greedyState_stabilizes (edge : Fin d → X → X) (seed : X → ℕ)
    (x : X) {n : ℕ} (h : seed x < n) :
    greedyState edge seed n x = greedyColor edge seed x := by
  change greedyState edge seed n x = greedyState edge seed (seed x+1) x
  refine Nat.le_induction rfl (fun k hk ih => ?_) n (Nat.succ_le_of_lt h)
  rw [greedyState,if_neg (by omega)]
  exact ih

theorem greedyColor_proper (edge : Fin d → X → X) (hSym : Symmetric edge)
    {seed : X → ℕ} (hseed : Proper edge seed) : Proper edge (greedyColor edge seed) := by
  have low (x : X) (i : Fin d) (hle : seed (edge i x) < seed x) :
      greedyColor edge seed x ≠ greedyColor edge seed (edge i x) := by
    change greedyState edge seed (seed x+1) x ≠ greedyColor edge seed (edge i x)
    rw [greedyState,if_pos rfl]
    have h := greedyState_stabilizes edge seed (edge i x) hle
    rw [← h]
    exact freshColor_ne _ i
  intro i x hne
  cases lt_or_gt_of_ne (hseed i x hne) with
  | inl h =>
    obtain ⟨j,hj⟩ := hSym i x hne
    have hh := low (edge i x) j (by simpa only [hj] using h)
    rw [hj] at hh
    exact hh.symm
  | inr h => exact low x i h

section Measurable
variable [MeasurableSpace X]

theorem greedyColor_measurable (edge : Fin d → X → X) (he : ∀ i, Measurable (edge i))
    {seed : X → ℕ} (hseed : Measurable seed) : Measurable (greedyColor edge seed) := by
  classical
  have hstate (n : ℕ) : Measurable (greedyState edge seed n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have htuple : Measurable (fun x i => greedyState edge seed n (edge i x)) :=
        measurable_pi_lambda _ (fun i => ih.comp (he i))
      have htest : MeasurableSet {x | seed x = n} :=
        hseed (measurableSet_singleton n)
      exact ((measurable_of_countable freshColor).comp htuple).piecewise htest ih
  have hprod : Measurable (fun p : ℕ × X => greedyState edge seed (p.1+1) p.2) :=
    measurable_from_prod_countable_right (fun n => hstate (n+1))
  exact hprod.comp (hseed.prodMk measurable_id)

theorem exists_countable_seed [MeasurableSpace.CountablySeparated X]
    (edge : Fin d → X → X) (he : ∀ i, Measurable (edge i)) :
    ∃ c : X → ℕ, Measurable c ∧ Proper edge c := by
  classical
  obtain ⟨b,hb,hbInj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (α := X)
  let test (n : ℕ) (x : X) : Prop :=
    ∀ i : Fin d, edge i x = x ∨ ∃ k : Fin n, b x k.val ≠ b (edge i x) k.val
  have hex (x : X) : ∃ n, test n x := by
    have hw (i : Fin d) : ∃ k, edge i x ≠ x → b x k ≠ b (edge i x) k := by
      by_cases h : edge i x = x
      · exact ⟨0,fun hn => (hn h).elim⟩
      · have hneq : b x ≠ b (edge i x) := fun hh => h (hbInj hh.symm)
        have he : ∃ k, b x k ≠ b (edge i x) k := by
          by_contra! hn
          exact hneq (funext hn)
        obtain ⟨k,hk⟩ := he
        exact ⟨k,fun _ => hk⟩
    choose k hk using hw
    let n := (Finset.univ : Finset (Fin d)).sup k + 1
    refine ⟨n,fun i => ?_⟩
    by_cases hi : edge i x = x
    · exact Or.inl hi
    · have hlt : k i < n := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
      exact Or.inr ⟨⟨k i,hlt⟩,hk i hi⟩
  have hm (n : ℕ) : MeasurableSet {x | test n x} := by
    have heq : {x | test n x} =
        ⋂ i : Fin d, {x | edge i x = x} ∪
          ⋃ k : Fin n, {x | b x k.val ≠ b (edge i x) k.val} := by
      ext x
      simp [test]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    have hE : {x | edge i x = x} = {x | b (edge i x) = b x} := by
      ext x
      simp [hbInj.eq_iff]
    rw [hE]
    refine (measurableSet_eq_fun (hb.comp (he i)) hb).union (MeasurableSet.iUnion fun k => ?_)
    exact (measurableSet_eq_fun ((measurable_pi_apply k.val).comp hb)
      ((measurable_pi_apply k.val).comp (hb.comp (he i)))).compl
  let Code := Σ n : ℕ, Fin n → Bool
  obtain ⟨enc,henc⟩ := exists_injective_nat Code
  let code (n : ℕ) (x : X) := enc ⟨n,fun i => b x i.val⟩
  have hcode (n : ℕ) : Measurable (code n) := by
    let f (u : Fin n → Bool) := enc ⟨n,u⟩
    exact (measurable_of_countable f).comp
      (measurable_pi_lambda _ (fun i => (measurable_pi_apply i.val).comp hb))
  let depth (x : X) := Nat.find (hex x)
  let seed (x : X) := code (depth x) x
  refine ⟨seed,Measurable.find hcode hm hex,?_⟩
  intro i x hi heq
  have hEq : (⟨depth x,fun j => b x j.val⟩ : Code) =
      ⟨depth (edge i x),fun j => b (edge i x) j.val⟩ := henc heq
  have hDepth : depth x = depth (edge i x) := congrArg Sigma.fst hEq
  have hx := (Nat.find_spec (hex x) i).resolve_left hi
  obtain ⟨j,hj⟩ := hx
  let read (s : Code) := if h : j.val < s.1 then s.2 ⟨j.val,h⟩ else false
  have hbit := congrArg read hEq
  have hi₁ : j.val < depth x := j.isLt
  have hi₂ : j.val < depth (edge i x) := hDepth ▸ hi₁
  exact hj (by simpa only [read,dif_pos hi₁,dif_pos hi₂] using hbit)

/-- A symmetric finite enumeration of Borel neighbors admits a proper Borel coloring. -/
theorem exists_borel_greedy_coloring [StandardBorelSpace X]
    (edge : Fin d → X → X) (he : ∀ i, Measurable (edge i)) (hs : Symmetric edge) :
    ∃ c : X → Fin (d+1), Measurable c ∧ Proper edge c := by
  obtain ⟨seed,hm,hproper⟩ := exists_countable_seed edge he
  exact ⟨greedyColor edge seed,greedyColor_measurable edge he hm,greedyColor_proper edge hs hproper⟩

end Measurable
end FiniteNeighborColoring
end LocalHirschHyperfinite
