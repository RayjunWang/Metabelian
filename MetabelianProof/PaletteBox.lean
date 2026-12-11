import MetabelianProof.PaletteWords
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option autoImplicit false
noncomputable section

namespace MetabelianHyperfinite.PaletteBox

open scoped BigOperators

variable {I J H K : Type*} [Fintype I] [Fintype J] [CommGroup H] [CommGroup K]

def eval (a : I → H) (v : I → ℤ) : H := ∏ i, a i ^ v i

theorem eval_zero (a : I → H) : eval a 0 = 1 := by
  simp [eval]

theorem eval_add (a : I → H) (v w : I → ℤ) : eval a (v+w) = eval a v * eval a w := by
  simp only [eval,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

theorem eval_neg (a : I → H) (v : I → ℤ) : eval a (-v) = (eval a v)⁻¹ := by
  simp only [eval,Pi.neg_apply,zpow_neg,Finset.prod_inv_distrib]

theorem eval_single [DecidableEq I] (a : I → H) (i : I) : eval a (Pi.single i 1) = a i := by
  rw [eval,Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]

theorem eval_extend (a : I → H) (b : J → K) (e : I ↪ J) (f : H →* K)
    (h : ∀ i, b (e i) = f (a i)) (v : I → ℤ) :
    eval b (Function.extend e v 0) = f (eval a v) := by
  classical
  let fext := Function.extend e v 0
  change ∏ j : J, b j ^ fext j = f (∏ i : I, a i ^ v i)
  rw [map_prod]
  calc
    (∏ j : J, b j ^ fext j) = ∏ j ∈ Finset.univ.map e, b j ^ fext j := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) (fun j _ hj => ?_)
      have hnot : ¬∃ i : I, e i = j := by
        rintro ⟨i,rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      rw [show fext j = 0 from Function.extend_apply' v (0 : J → ℤ) j hnot, zpow_zero]
    _ = _ := by
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro i _
      simp only [h, map_zpow]
      rw [show fext (e i) = v i from e.injective.extend_apply v 0 i]

def coords (I : Type*) [Fintype I] (r : ℕ) : Finset (I → ℤ) := by
  classical
  exact Fintype.piFinset fun _ : I => Finset.Icc (-(r : ℤ)) (r : ℤ)

@[simp] theorem mem_coords {r : ℕ} {v : I → ℤ} :
    v ∈ coords I r ↔ ∀ i, -(r : ℤ) ≤ v i ∧ v i ≤ (r : ℤ) := by
  classical
  simp only [coords,Fintype.mem_piFinset,Finset.mem_Icc]

def box (a : I → H) (r : ℕ) : Finset H := by
  classical
  exact (coords I r).image (eval a)

@[simp] theorem mem_box {a : I → H} {r : ℕ} {h : H} :
    h ∈ box a r ↔ ∃ v : I → ℤ, (∀ i, -(r : ℤ) ≤ v i ∧ v i ≤ (r : ℤ)) ∧ eval a v = h := by
  classical
  simp only [box,Finset.mem_image,mem_coords]

theorem box_card (a : I → H) (r : ℕ) : (box a r).card ≤ (2*r+1) ^ Fintype.card I := by
  classical
  refine (Finset.card_image_le (s := coords I r)).trans ?_
  apply le_of_eq
  have hc : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2*r+1 := by
    rw [Int.card_Icc]
    omega
  simp [coords,Fintype.card_piFinset,hc]

theorem box_one (a : I → H) (r : ℕ) : 1 ∈ box a r :=
  mem_box.mpr ⟨0,fun _ => by simp,eval_zero a⟩

theorem box_inv (a : I → H) {r : ℕ} {h : H} (hh : h ∈ box a r) : h⁻¹ ∈ box a r := by
  obtain ⟨v,hv,rfl⟩ := mem_box.mp hh
  refine mem_box.mpr ⟨-v,fun i => ?_,eval_neg a v⟩
  have hi := hv i
  change -(r : ℤ) ≤ -(v i) ∧ -(v i) ≤ (r : ℤ)
  omega

theorem box_mul (a : I → H) {r s : ℕ} {h k : H}
    (hh : h ∈ box a r) (hk : k ∈ box a s) : h*k ∈ box a (r+s) := by
  obtain ⟨v,hv,rfl⟩ := mem_box.mp hh
  obtain ⟨w,hw,rfl⟩ := mem_box.mp hk
  refine mem_box.mpr ⟨v+w,fun i => ?_,eval_add a v w⟩
  have hvi := hv i
  have hwi := hw i
  change -((r+s : ℕ) : ℤ) ≤ v i + w i ∧ v i + w i ≤ ((r+s : ℕ) : ℤ)
  omega

theorem box_mono (a : I → H) {r s : ℕ} (hrs : r ≤ s) : box a r ⊆ box a s := by
  intro h hh
  obtain ⟨v,hv,he⟩ := mem_box.mp hh
  exact mem_box.mpr ⟨v,fun i => by have hi := hv i; omega,he⟩

theorem box_single (a : I → H) (i : I) : a i ∈ box a 1 := by
  classical
  exact mem_box.mpr ⟨Pi.single i 1,fun j => by
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h],eval_single a i⟩

theorem box_map {a : I → H} {b : J → K} (e : I ↪ J) (f : H →* K)
    (h : ∀ i, b (e i) = f (a i)) {r : ℕ} {g : H} (hg : g ∈ box a r) :
    f g ∈ box b r := by
  obtain ⟨v,hv,rfl⟩ := mem_box.mp hg
  refine mem_box.mpr ⟨Function.extend e v 0,fun j => ?_,eval_extend a b e f h v⟩
  by_cases hi : ∃ i : I, e i = j
  · obtain ⟨i,rfl⟩ := hi
    rw [e.injective.extend_apply]
    exact hv i
  · rw [Function.extend_apply' _ _ _ hi]
    simp

end MetabelianHyperfinite.PaletteBox
