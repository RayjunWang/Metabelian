import Definitions.Def_MetabelianHorizontal
import MetabelianProof.PaletteDistinct
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace MetabelianHyperfinite.PaletteScale

open LocalHirschHyperfinite.FiniteNeighborColoring

def tripleExp (r : ℕ) : ℕ := 2 ^ (2 ^ (2 ^ r))

def slope (K step S : ℕ) : ℕ := K*(step+1)+step+S+20

def palette (K step S R : ℕ) : ℕ := tripleExp (slope K step S * (R+1))

theorem palette_pos (K step S R : ℕ) : 1 ≤ palette K step S R := by
  unfold palette tripleExp
  exact Nat.one_le_pow _ _ (by decide)

private theorem two_pow_le {a b : ℕ} (h : a ≤ b) : (2 : ℕ)^a ≤ 2^b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

private theorem two_pow_pos (a : ℕ) : 1 ≤ (2 : ℕ)^a := Nat.one_le_pow _ _ (by decide)

private theorem le_two_pow (a : ℕ) : a ≤ (2 : ℕ)^a := a.lt_two_pow_self.le

private theorem add_exp_bound {a b c d : ℕ} (hc : c ≤ 2^a) (hd : d ≤ 2^b) :
    c+d ≤ (2 : ℕ)^(a+b+1) := by
  calc
    c+d ≤ 2^(a+b) + 2^(a+b) :=
      Nat.add_le_add (hc.trans (two_pow_le (by omega))) (hd.trans (two_pow_le (by omega)))
    _ = _ := by rw [pow_succ,mul_two]

private theorem square_le_exp {n : ℕ} (hn : 8 ≤ n) : n^2+2 ≤ (2 : ℕ)^(n-1) := by
  suffices h : ∀ j : ℕ, (j+8)^2+2 ≤ (2 : ℕ)^(j+7) by
    have hh : n-8+8 = n := by omega
    calc
      n^2+2 = (n-8+8)^2+2 := by rw [hh]
      _ ≤ 2^(n-8+7) := h (n-8)
      _ = _ := by congr 1; omega
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    have hnn : 0 ≤ (j : ℤ)^2 := sq_nonneg _
    have hj : (j+1+8)^2+2 ≤ 2*((j+8)^2+2) := by
      exact_mod_cast (show ((j : ℤ)+1+8)^2+2 ≤ 2*(((j : ℤ)+8)^2+2) by nlinarith)
    rw [show j.succ + 7 = j+7+1 by omega,pow_succ (2 : ℕ) (j+7)]
    exact hj.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (Nat.mul_comm _ _))

private theorem shifted_linear (R step : ℕ) : R+step+1 ≤ (step+1)*(R+1) := by
  rw [Nat.mul_succ,Nat.succ_mul]
  omega

private theorem slope_bound {K step S R : ℕ} :
    K*(R+step+1)+S+4 ≤ slope K step S * (R+1) := by
  calc
    K*(R+step+1)+S+4 ≤ (K*(step+1))*(R+1)+(S+4)*(R+1) := by
      rw [Nat.add_assoc]
      have hk := (Nat.mul_le_mul_left K (shifted_linear R step)).trans_eq (Nat.mul_assoc _ _ _).symm
      exact Nat.add_le_add hk (Nat.le_mul_of_pos_right _ (by omega))
    _ = (K*(step+1)+S+4)*(R+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold slope; omega)

private theorem slope_ge (K step S R : ℕ) :
    step+20 ≤ slope K step S*(R+1) := by
  exact (show step+20 ≤ slope K step S by unfold slope; omega).trans
    (Nat.le_mul_of_pos_right _ (by omega))

private theorem degree_exp {K step S R d : ℕ} (hd : d ≤ K^(R+step+1)) :
    S * 4^d ≤ (2 : ℕ) ^ (2^(K*(R+step+1)+S+3)) := by
  let a := K*(R+step+1)
  have hdi : d ≤ (2 : ℕ)^a := by
    refine hd.trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (le_two_pow K) _
  have hSd : S+2*d ≤ (2 : ℕ)^(a+S+3) := by
    have hg : 2*d ≤ (2 : ℕ)^(a+1) := by
      rw [pow_succ]
      exact (Nat.mul_le_mul_left 2 hdi).trans_eq (Nat.mul_comm _ _)
    exact (add_exp_bound (le_two_pow S) hg).trans (two_pow_le (by omega))
  calc
    S*4^d ≤ 2^S * (2 : ℕ)^(2*d) := by
      rw [pow_mul]
      exact Nat.mul_le_mul_right _ (le_two_pow S)
    _ = 2^(S+2*d) := (pow_add _ _ _).symm
    _ ≤ _ := two_pow_le hSd

private theorem one_round_bound (d q : ℕ) :
    paletteBound d (tripleExp q) ≤ (2 : ℕ)^((2^q+3)*d) := by
  let a := (2 : ℕ)^q
  have hcl : Nat.clog 2 (tripleExp q) ≤ 2^a := Nat.clog_le_of_le_pow le_rfl
  have ha : 1 ≤ (2 : ℕ)^a := two_pow_pos _
  have hval : 1+2*binaryWidth (tripleExp q) ≤ (2 : ℕ)^(a+3) := by
    unfold binaryWidth
    rw [pow_add]
    have htwo : (2 : ℕ)^3 = 8 := by decide
    rw [htwo]
    omega
  unfold paletteBound
  rw [pow_mul]
  exact Nat.pow_le_pow_left hval _

/-- One palette reduction at the next ambient radius fits the previous palette. -/
theorem palette_step {K step S R d : ℕ} (hd : d ≤ K^(R+step+1)) :
    paletteBound (S*4^d) (palette K step S (R+step)) ≤ palette K step S R := by
  let C := slope K step S
  let q := C*(R+1)
  let t := C*(R+step+1)
  let a := K*(R+step+1)+S+3
  have hq' : step+20 ≤ q := slope_ge K step S R
  have hq : 8 ≤ q := by omega
  have hstep : step+1 ≤ q := by omega
  have hA : a+1 ≤ q := slope_bound
  have ht : t ≤ q^2 := by
    calc
      t ≤ C*((step+1)*(R+1)) := Nat.mul_le_mul_left _ (shifted_linear R step)
      _ = q*(step+1) := by unfold q; ring
      _ ≤ q*q := Nat.mul_le_mul_left _ hstep
      _ = q^2 := (pow_two _).symm
  have hsum : t+3+2^a ≤ (2 : ℕ)^q + 1 := by
    have hsq := square_le_exp hq
    have ha := two_pow_le (by omega : a ≤ q-1)
    have he : (2 : ℕ)^(q-1) + 2^(q-1) = 2^q := by
      calc
        _ = 2^(q-1+1) := by rw [pow_succ,mul_two]
        _ = _ := by congr 1
    omega
  have hadd : t+2+2^a ≤ (2 : ℕ)^q := by omega
  have hcoef : (2 : ℕ)^t+3 ≤ 2^(t+2) := by
    rw [pow_add]
    have h₀ := two_pow_pos t
    norm_num
    omega
  have he := degree_exp (S:=S) hd
  change paletteBound (S*4^d) (tripleExp t) ≤ tripleExp q
  apply (one_round_bound _ _).trans
  unfold tripleExp
  apply two_pow_le
  calc
    (2^t+3)*(S*4^d) ≤ (2 : ℕ)^(t+2)*2^(2^a) := Nat.mul_le_mul hcoef he
    _ = 2^(t+2+2^a) := (pow_add _ _ _).symm
    _ ≤ 2^(2^q) := two_pow_le hadd

theorem palette_start {K step S R d i M : ℕ} (hd : d ≤ K^(R+1)) (hi : i ≤ R) (hM : M ≤ 2^i) :
    1 + S*(2*(4^i*M)+1)^(2*d) ≤ palette K step S R := by
  let t := 4^i*M
  let c := (K+3)*(R+1)
  let q := slope K step S * (R+1)
  have ht : t ≤ (2 : ℕ)^(3*i) := by
    calc
      t ≤ 4^i*(2 : ℕ)^i := Nat.mul_le_mul_left _ hM
      _ = 2^(2*i+i) := by rw [pow_add,pow_mul]; norm_num
      _ = _ := by congr 1; omega
  have ht' : 2*t+1 ≤ (2 : ℕ)^(3*i+2) := by
    rw [pow_add]
    have hpos := two_pow_pos (3*i)
    norm_num
    omega
  have hD : d ≤ (2 : ℕ)^(K*(R+1)) := by
    refine hd.trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (le_two_pow K) _
  have hi' : 3*i+2 ≤ (2 : ℕ)^(3*(R+1)) :=
    (show 3*i+2 ≤ 3*(R+1) by omega).trans (le_two_pow _)
  have he : (3*i+2)*(2*d) ≤ (2 : ℕ)^(c+1) := by
    calc
      _ ≤ 2^(3*(R+1)) * (2*(2 : ℕ)^(K*(R+1))) :=
        Nat.mul_le_mul hi' (Nat.mul_le_mul_left _ hD)
      _ = _ := by
        unfold c
        rw [show (K+3)*(R+1)+1 = 3*(R+1)+(K*(R+1)+1) by ring,pow_add,pow_succ,
          mul_comm (2^(K*(R+1))) 2]
  have hq : S+c+3 ≤ q := by
    calc
      S+c+3 ≤ c+(S+3)*(R+1) := by
        have h : S+3 ≤ (S+3)*(R+1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      _ = ((K+3)+(S+3))*(R+1) := by unfold c; ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        unfold slope
        have h : K ≤ K*(step+1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
  have hpow : S+(3*i+2)*(2*d)+1 ≤ (2 : ℕ)^q := by
    have hh := add_exp_bound (le_two_pow S) he
    have h₁ : S+(3*i+2)*(2*d)+1 ≤ (2 : ℕ)^(S+c+3) := by
      rw [show S+c+3 = S+(c+1)+1+1 by omega,pow_succ,mul_two]
      have hp := two_pow_pos (S+(c+1)+1)
      omega
    exact h₁.trans (two_pow_le hq)
  have hBase : S*(2*t+1)^(2*d) ≤ (2 : ℕ)^(S+(3*i+2)*(2*d)) := by
    rw [pow_add,pow_mul (2 : ℕ) (3*i+2) (2*d)]
    exact Nat.mul_le_mul (le_two_pow S) (Nat.pow_le_pow_left ht' _)
  change 1 + S*(2*t+1)^(2*d) ≤ tripleExp q
  apply (le_trans ?_ (two_pow_le (hpow.trans (le_two_pow _))))
  rw [pow_succ,mul_two]
  have hp := two_pow_pos (S+(3*i+2)*(2*d))
  omega

theorem binaryTower_add_three (n : ℕ) : binaryTower (n+3) = tripleExp (binaryTower n) := rfl

private theorem binaryTower_pos (n : ℕ) : 1 ≤ binaryTower n := by
  cases n with
  | zero => decide
  | succ n => exact two_pow_pos _

private theorem binaryTower_mono : Monotone binaryTower := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_two_pow _

private theorem binaryTower_ge (n : ℕ) : n+1 ≤ binaryTower n := by
  induction n with
  | zero => decide
  | succ n ih =>
    exact ih.trans_lt (binaryTower n).lt_two_pow_self

theorem logStar_spec (n : ℕ) : n ≤ binaryTower (logStar n) := by
  have h : {t : ℕ | n ≤ binaryTower t}.Nonempty :=
    ⟨n,Nat.le_trans (Nat.le_succ n) (binaryTower_ge n)⟩
  exact Nat.sInf_mem h

theorem logStar_le_of_le_tower {n k : ℕ} (h : n ≤ binaryTower k) : logStar n ≤ k :=
  Nat.sInf_le h

theorem logStar_mono : Monotone logStar :=
  fun _ b h => logStar_le_of_le_tower (h.trans (logStar_spec b))

private theorem two_mul_le_exp {n : ℕ} (hn : 1 ≤ n) : 2*n ≤ (2 : ℕ)^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ,mul_two]
    omega

private theorem binaryTower_doubles (n c : ℕ) : (2 : ℕ)^c * binaryTower n ≤ binaryTower (n+c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    calc
      _ = 2*(2^c * binaryTower n) := by rw [pow_succ]; ring
      _ ≤ 2*binaryTower (n+c) := Nat.mul_le_mul_left 2 ih
      _ ≤ _ := two_mul_le_exp (binaryTower_pos _)

theorem palette_logStar (K step S R : ℕ) :
    logStar (palette K step S R) ≤ (slope K step S+3)*(1+logStar (R+1)) := by
  let C := slope K step S
  let k := logStar (R+1)
  have hk : R+1 ≤ binaryTower k := logStar_spec _
  have hq : C*(R+1) ≤ binaryTower (k+C) := by
    calc
      _ ≤ (2 : ℕ)^C * binaryTower k := Nat.mul_le_mul (le_two_pow C) hk
      _ ≤ _ := binaryTower_doubles k C
  have hp : palette K step S R ≤ binaryTower (k+C+3) := by
    rw [binaryTower_add_three]
    exact two_pow_le (two_pow_le (two_pow_le hq))
  have h₁ := logStar_le_of_le_tower hp
  have hc : 1 ≤ C+3 := by omega
  have hh : k ≤ (C+3)*k := by
    simpa using Nat.mul_le_mul_right k hc
  calc
    _ ≤ k+C+3 := h₁
    _ ≤ (C+3)*(1+k) := by rw [Nat.mul_add,mul_one]; omega

end MetabelianHyperfinite.PaletteScale
