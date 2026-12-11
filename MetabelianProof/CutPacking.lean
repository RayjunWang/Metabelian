import MetabelianProof.CutWord
import MetabelianProof.PaletteBox

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord PaletteBox LocalHirschHyperfinite

variable {H X : Type*} [CommGroup H] [MulAction H X] {B : Finset H}

private theorem word_pow (h : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) {g : H} (hg : g ∈ B)
    (n : ℤ) : IsWord B n.natAbs (g ^ n) := by
  have hNat (m : ℕ) : IsWord B m (g ^ m) := by
    induction m with
    | zero => simpa using word_one B 0
    | succ m ih => rw [pow_succ]; exact word_mul ih (isWord_single hg)
  cases n with
  | ofNat n => simpa using hNat n
  | negSucc n =>
    have hh := word_inv h (hNat (n + 1))
    simpa only [Int.natAbs_negSucc, zpow_negSucc] using hh

theorem word_eval (h : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) (v : B → ℤ) (q : ℕ)
    (hv : ∀ i, (v i).natAbs ≤ q) :
    IsWord B (B.card * q) (eval (fun i : B => (i : H)) v) := by
  classical
  have hProd (K : Finset B) : IsWord B (K.card * q) (∏ i ∈ K, (i : H) ^ (v i)) := by
    induction K using Finset.induction_on with
    | empty => simpa using word_one B 0
    | @insert i K hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact word_mul (word_mono (fun _ h => h) (hv i) (word_pow h i.property (v i))) ih
  simpa only [eval, Finset.card_univ, Fintype.card_coe] using hProd Finset.univ

theorem word_has_coefficients {r : ℕ} {g : H} (hg : IsWord B r g) :
    ∃ v : B → ℤ, (∀ i, (v i).natAbs ≤ r) ∧ eval (fun i : B => (i : H)) v = g := by
  classical
  obtain ⟨w, hw, hLetters, rfl⟩ := hg
  suffices h : ∃ v : B → ℤ, (∀ i, (v i).natAbs ≤ w.length) ∧
      eval (fun i : B => (i : H)) v = w.prod by
    obtain ⟨v, hv, he⟩ := h
    exact ⟨v, fun i => (hv i).trans hw, he⟩
  clear hw
  induction w with
  | nil => exact ⟨0, by simp, by simp [eval_zero]⟩
  | cons b w ih =>
    obtain ⟨v, hv, he⟩ := ih (fun g hg => hLetters g (List.mem_cons_of_mem _ hg))
    let i : B := ⟨b, hLetters b List.mem_cons_self⟩
    refine ⟨Pi.single i 1 + v, ?_, ?_⟩
    · intro j
      rw [Pi.add_apply, List.length_cons]
      have h1 : (Pi.single (M := fun _ : B => ℤ) i (1 : ℤ) j).natAbs ≤ 1 := by
        by_cases h : j = i
        · subst j; simp
        · simp [Pi.single_eq_of_ne h]
      have hj := hv j
      exact (Int.natAbs_add_le _ _).trans (by omega)
    · rw [eval_add, eval_single, he, List.prod_cons]

variable [Countable H] [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul H X]

/-- A word-metric net has uniformly bounded degree at six times its
separation radius. The bound is independent of the radius and stabilizers. -/
theorem word_packing (hInv : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B) (N : ℕ)
    (x : X) (Z : Finset X)
    (hZ : ∀ y ∈ Z, (wordNear (X := X) B hInv).near (6 * N) x y)
    (hSep : ∀ y ∈ Z, ∀ z ∈ Z, (wordNear (X := X) B hInv).near N y z → y = z) :
    Z.card ≤ (12 * max 1 B.card + 1) ^ B.card := by
  classical
  let m := max 1 B.card
  let q := N / m
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hmq : q * m ≤ N := Nat.div_mul_le_self _ _
  have hN : N < (q + 1) * m :=
    (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have hBudget : B.card * q ≤ N := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left q (le_max_right 1 B.card)).trans hmq
  have hRep (y : Z) : ∃ v : B → ℤ, (∀ i, (v i).natAbs ≤ 6 * N) ∧
      eval (fun i : B => (i : H)) v • x = y.val := by
    obtain ⟨g, hg, hgy⟩ := (wordNear_near_iff (hInv := hInv)).mp (hZ y y.property)
    obtain ⟨v, hv, he⟩ := word_has_coefficients hg
    exact ⟨v, hv, he ▸ hgy⟩
  choose v hv hEq using hRep
  let raw (y : Z) (i : B) := (v y i + (6 * N : ℕ)) / ((q + 1 : ℕ) : ℤ)
  have hraw (y : Z) (i : B) : 0 ≤ raw y i ∧ raw y i ≤ (12 * m : ℕ) := by
    have hpos : (0 : ℤ) < ((q + 1 : ℕ) : ℤ) := by positivity
    have hbox : -((6 * N : ℕ) : ℤ) ≤ v y i ∧ v y i ≤ (6 * N : ℕ) := by
      apply abs_le.mp
      rw [← Int.natCast_natAbs]
      exact_mod_cast hv y i
    have hmain : (12 * N : ℕ) < (q + 1) * (12 * m) := by
      have ht := Nat.mul_lt_mul_of_pos_left hN (by decide : 0 < 12)
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ht
    constructor
    · exact Int.ediv_nonneg (by omega) hpos.le
    · have hcmp : v y i + (6 * N : ℕ) < ((12 * m : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) := by
        have hlo : v y i + (6 * N : ℕ) ≤ ((12 * N : ℕ) : ℤ) := by omega
        have hup : ((12 * N : ℕ) : ℤ) < ((12 * m : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_comm (q+1) (12*m) ▸ hmain)
        exact hlo.trans_lt hup
      exact le_of_lt ((Int.ediv_lt_iff_lt_mul hpos).mpr hcmp)
  let bin (y : Z) (i : B) : Fin (12 * m + 1) := ⟨(raw y i).toNat, by
    have h : ((raw y i).toNat : ℤ) ≤ ((12 * m : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (hraw y i).1]
      exact (hraw y i).2
    exact Nat.lt_succ_of_le (by exact_mod_cast h)⟩
  have hinj : Function.Injective bin := by
    intro y z hEqBin
    have hdiff (i : B) : (v z i - v y i).natAbs ≤ q := by
      have hNat := congrArg Fin.val (congrFun hEqBin i)
      change (raw y i).toNat = (raw z i).toNat at hNat
      have hcode : raw y i = raw z i := by
        have hy := (hraw y i).1
        have hz := (hraw z i).1
        omega
      have hpos : (0 : ℤ) < ((q+1 : ℕ) : ℤ) := by positivity
      have heY := Int.emod_add_mul_ediv (v y i + (6 * N : ℕ)) ((q + 1 : ℕ) : ℤ)
      have heZ := Int.emod_add_mul_ediv (v z i + (6 * N : ℕ)) ((q + 1 : ℕ) : ℤ)
      change _ + ((q + 1 : ℕ) : ℤ) * raw y i = _ at heY
      change _ + ((q + 1 : ℕ) : ℤ) * raw z i = _ at heZ
      rw [hcode] at heY
      have hY0 := Int.emod_nonneg (v y i + (6 * N : ℕ)) hpos.ne'
      have hY1 := Int.emod_lt_of_pos (v y i + (6 * N : ℕ)) hpos
      have hZ0 := Int.emod_nonneg (v z i + (6 * N : ℕ)) hpos.ne'
      have hZ1 := Int.emod_lt_of_pos (v z i + (6 * N : ℕ)) hpos
      omega
    let g := eval (fun i : B => (i : H)) (v z - v y)
    have hg : IsWord B N g :=
      word_mono (fun _ h => h) hBudget (word_eval hInv (v z - v y) q hdiff)
    apply Subtype.ext
    apply hSep y y.property z z.property
    apply (wordNear_near_iff (hInv := hInv)).mpr
    refine ⟨g, hg, ?_⟩
    rw [← hEq y, ← mul_smul, ← hEq z]
    have he : g * eval (fun i : B => (i : H)) (v y) = eval (fun i : B => (i : H)) (v z) := by
      dsimp only [g]
      rw [sub_eq_add_neg, eval_add, eval_neg, inv_mul_cancel_right]
    rw [he]
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective bin hinj

end MetabelianHyperfinite.Cut
