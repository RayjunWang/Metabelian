import Definitions.Def_MetabelianCells
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

set_option autoImplicit false

namespace MetabelianHyperfinite
open Set

namespace ProperIntegerLength

private abbrev Letter := ℕ × Bool

private def cost (w : List Letter) : ℕ := (w.map fun a => a.1 + 1).sum

private def letterValue {G : Type*} [Group G] (e : ℕ → G) (a : Letter) : G :=
  if a.2 then (e a.1)⁻¹ else e a.1

private def value {G : Type*} [Group G] (e : ℕ → G) (w : List Letter) : G :=
  (w.map (letterValue e)).prod

private def inverseWord (w : List Letter) : List Letter :=
  (w.map fun a => (a.1, !a.2)).reverse

private theorem cost_inverse (w : List Letter) : cost (inverseWord w) = cost w := by
  simp [cost, inverseWord, List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def]

private theorem value_inverse {G : Type*} [Group G] (e : ℕ → G) (w : List Letter) :
    value e (inverseWord w) = (value e w)⁻¹ := by
  rw [value, value, List.prod_inv_reverse]
  simp only [inverseWord, List.map_reverse, List.map_map]
  congr 3
  funext a
  cases a with
  | mk n b => cases b <;> simp [letterValue]

private def encode : List Letter → List (Option Bool)
  | [] => []
  | a :: w => List.replicate a.1 none ++ some a.2 :: encode w

private def decode (run : ℕ) : List (Option Bool) → List Letter
  | [] => []
  | none :: digits => decode (run+1) digits
  | some b :: digits => (run,b) :: decode 0 digits

private theorem decode_prefix (i run : ℕ) (b : Bool) (digits : List (Option Bool)) :
    decode run (List.replicate i none ++ some b :: digits) =
      (run+i,b) :: decode 0 digits := by
  induction i generalizing run with
  | zero => simp [decode]
  | succ i ih =>
    simp only [List.replicate_succ, List.cons_append, decode, ih]
    congr 2
    omega

private theorem decode_encode (w : List Letter) : decode 0 (encode w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [encode, decode_prefix, ih]

private theorem length_encode (w : List Letter) : (encode w).length = cost w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [encode, List.length_append, List.length_replicate, List.length_cons,
      ih, cost, List.map_cons, List.sum_cons]
    omega

private theorem exists_value {G : Type*} [Group G] (e : ℕ → G)
    (he : Function.Surjective e) (g : G) :
    ∃ n : ℕ, ∃ w : List Letter, value e w = g ∧ cost w ≤ n := by
  obtain ⟨i, rfl⟩ := he g
  exact ⟨i+1, [(i,false)], by simp [value, letterValue], by simp [cost]⟩

private noncomputable def wordLength {G : Type*} [Group G] (e : ℕ → G)
    (he : Function.Surjective e) (g : G) : ℕ := by
  classical
  exact Nat.find (exists_value e he g)

private theorem wordLength_le {G : Type*} [Group G] (e : ℕ → G)
    (he : Function.Surjective e) (g : G) {r : ℕ} :
    wordLength e he g ≤ r ↔ ∃ w : List Letter, value e w = g ∧ cost w ≤ r := by
  classical
  constructor
  · intro h
    obtain ⟨w, hw, hc⟩ := Nat.find_spec (exists_value e he g)
    exact ⟨w, hw, hc.trans h⟩
  · exact Nat.find_min' (exists_value e he g)

private theorem eq_of_padded_eq {A : Type*} {r : ℕ} {u v : List A}
    (hu : u.length ≤ r) (hv : v.length ≤ r)
    (h : ∀ i : Fin r, u[i.val]? = v[i.val]?) : u = v := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < r
  · exact h ⟨i,hi⟩
  · rw [List.getElem?_eq_none (hu.trans (Nat.le_of_not_gt hi)),
      List.getElem?_eq_none (hv.trans (Nat.le_of_not_gt hi))]

/-- Every countable group has a proper integer length with exponential ball
growth. The (i)-th enumerated generator and its inverse have cost (i+1). -/
noncomputable def ofCountable (G : Type*) [Group G] [Countable G] : ProperIntegerLength G := by
  classical
  let e : ℕ → G := Classical.choose (exists_surjective_nat G)
  have he : Function.Surjective e := Classical.choose_spec (exists_surjective_nat G)
  let ℓ := wordLength e he
  have hmem (g : G) (r : ℕ) : ℓ g ≤ r ↔ ∃ w : List Letter, value e w = g ∧ cost w ≤ r :=
    wordLength_le e he g
  have hcard (r : ℕ) : {g | ℓ g ≤ r}.Finite ∧ {g | ℓ g ≤ r}.encard ≤ (4 : ℕ∞)^r := by
    let Ball := {g : G // ℓ g ≤ r}
    have hw (g : Ball) : ∃ w : List Letter, value e w = g.val ∧ cost w ≤ r :=
      (hmem g.val r).1 g.property
    choose w hwval hwcost using hw
    let f (g : Ball) (i : Fin r) := (encode (w g))[i.val]?
    have hf : Function.Injective f := by
      intro a b hab
      have henc := eq_of_padded_eq
        ((length_encode _).trans_le (hwcost a)) ((length_encode _).trans_le (hwcost b))
        (fun i => congrFun hab i)
      have hwords : w a = w b := (decode_encode _).symm.trans
        ((congrArg (decode 0) henc).trans (decode_encode _))
      exact Subtype.ext ((hwval a).symm.trans ((congrArg (value e) hwords).trans (hwval b)))
    letI : Finite (↑{g : G | ℓ g ≤ r}) := Finite.of_injective f hf
    refine ⟨Set.toFinite _, ?_⟩
    have hN : Nat.card Ball ≤ Nat.card (Fin r → Option (Option Bool)) := Nat.card_le_card_of_injective f hf
    have hT : Nat.card (Fin r → Option (Option Bool)) = 4^r := by
      rw [Nat.card_eq_fintype_card]
      simp
    rw [hT] at hN
    change ENat.card (↑{g : G | ℓ g ≤ r}) ≤ _
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hN
  refine {
    len := ℓ
    len_one := Nat.eq_zero_of_le_zero ((hmem 1 0).2 ⟨[],rfl,le_rfl⟩)
    len_inv := ?_
    len_mul := ?_
    finite_ball := fun r => (hcard r).1
    exponential_ball := ⟨4, by decide, fun r => ?_⟩ }
  · have inv_le (g : G) : ℓ g⁻¹ ≤ ℓ g := by
      obtain ⟨w, hw, hb⟩ := (hmem g (ℓ g)).1 le_rfl
      exact (hmem g⁻¹ (ℓ g)).2
        ⟨inverseWord w, (value_inverse e w).trans (congrArg Inv.inv hw), (cost_inverse w).trans_le hb⟩
    intro g
    exact le_antisymm (inv_le g) (by simpa only [inv_inv] using inv_le g⁻¹)
  · intro g k
    obtain ⟨u, hu, huc⟩ := (hmem g (ℓ g)).1 le_rfl
    obtain ⟨v, hv, hvc⟩ := (hmem k (ℓ k)).1 le_rfl
    exact (hmem (g*k) (ℓ g + ℓ k)).2
      ⟨u++v, by simpa only [value, List.map_append, List.prod_append] using congrArg₂ (· * ·) hu hv,
        by simpa only [cost, List.map_append, List.sum_append] using Nat.add_le_add huc hvc⟩
  · exact (hcard r).2.trans (by
      change (4 : ℕ∞)^r ≤ 4^(r+1)
      exact pow_le_pow_right₀ (by decide : (1 : ℕ∞) ≤ 4) (Nat.le_succ _))

end ProperIntegerLength
end MetabelianHyperfinite
