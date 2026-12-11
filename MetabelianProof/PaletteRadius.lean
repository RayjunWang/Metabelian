import MetabelianProof.PaletteLocality
import MetabelianProof.PaletteScale
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace LocalHirschHyperfinite.FiniteNeighborColoring

private theorem n_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem square_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n*n ≤ 2^n := by
  refine Nat.le_induction (by decide) (fun k hk ih => ?_) n hn
  rw [pow_succ]
  have hmul : 3*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
  calc
    (k+1)*(k+1) = k*k+(k+k+1) := by ring
    _ ≤ k*k+k*k := Nat.add_le_add_left (by omega) _
    _ = (k*k)*2 := by ring
    _ ≤ 2^k*2 := Nat.mul_le_mul_right 2 ih

private theorem step_of_exp_bound {m n : ℕ} (d : ℕ) (h : m ≤ 2^n) :
    bitPalette d m ≤ ((n+1)*2)^d := by
  simp only [bitPalette, binaryWidth]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right 2
    (Nat.add_le_add_right (Nat.clog_le_of_le_pow h) 1)) _

private theorem twice_power_succ (n : ℕ) : (2^n + 1)*2 ≤ 2^(n+2) := by
  have hpos : 0 < 2^n := by positivity
  rw [pow_add]
  change (2^n+1)*2 ≤ 2^n*4
  omega

set_option maxHeartbeats 1500000 in
/-- The local rule reads fewer than R+1 layers of the chart for a suitable
radius R whenever the initial palettes have a uniform double-exponential bound. -/
theorem exists_radius_for_double_exp (d b : ℕ) (M : ℕ → ℕ)
    (hM : ∀ R, M R ≤ 2^(2^(b*(R+1)))) :
    ∃ R : ℕ, compressedRadius d (M R) ≤ R := by
  let B₀ := 2*b+2
  let B₁ := (d*B₀+1)*2
  let B₂ := (d*(B₁+1)+1)*2
  let a := 4*(d+B₂+2)
  let t := 2^a
  let R := 2^t
  have ht : 1 ≤ t := Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
  have hR : 1 ≤ R := Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
  let L := b*(R+1)
  have hL : L+2 ≤ B₀*R := by
    dsimp [L,B₀]
    calc
      b*(R+1)+2 ≤ b*(R+R)+2*R :=
        Nat.add_le_add (Nat.mul_le_mul_left b (by omega)) (by omega)
      _ = (2*b+2)*R := by ring
  have h₁ : bitPalette d (M R) ≤ 2^(d*(L+2)) := by
    calc
      _ ≤ ((2^L+1)*2)^d := step_of_exp_bound d (hM R)
      _ ≤ (2^(L+2))^d := Nat.pow_le_pow_left (twice_power_succ L) _
      _ = 2^(d*(L+2)) := by rw [← pow_mul, Nat.mul_comm (L+2) d]
  have h₁a : (d*(L+2)+1)*2 ≤ 2^(B₁+t) := by
    calc
      _ ≤ (d*(B₀*R)+R)*2 :=
        Nat.mul_le_mul_right 2 (Nat.add_le_add (Nat.mul_le_mul_left d hL) hR)
      _ = B₁*R := by dsimp [B₁]; ring
      _ ≤ 2^B₁*2^t := Nat.mul_le_mul ((n_le_two_pow _).trans' (Nat.le_succ _)) le_rfl
      _ = _ := (pow_add _ _ _).symm
  have h₂ : bitPalette d (bitPalette d (M R)) ≤ 2^(d*(B₁+t)) := by
    calc
      _ ≤ ((d*(L+2)+1)*2)^d := step_of_exp_bound d h₁
      _ ≤ (2^(B₁+t))^d := Nat.pow_le_pow_left h₁a _
      _ = 2^(d*(B₁+t)) := by rw [← pow_mul, Nat.mul_comm (B₁+t) d]
  have h₂a : (d*(B₁+t)+1)*2 ≤ 2^(B₂+a) := by
    have hbt : B₁+t ≤ (B₁+1)*t := by
      have hh := Nat.mul_le_mul_left B₁ ht
      rw [Nat.mul_one] at hh
      rw [Nat.add_mul, one_mul]
      omega
    calc
      _ ≤ (d*((B₁+1)*t)+t)*2 :=
        Nat.mul_le_mul_right 2 (Nat.add_le_add (Nat.mul_le_mul_left d hbt) ht)
      _ = B₂*t := by dsimp [B₂]; ring
      _ ≤ 2^B₂*2^a := Nat.mul_le_mul ((n_le_two_pow _).trans' (Nat.le_succ _)) le_rfl
      _ = _ := (pow_add _ _ _).symm
  have h₃ : bitPalette d (bitPalette d (bitPalette d (M R))) ≤ 2^(d*(B₂+a)) := by
    calc
      _ ≤ ((d*(B₁+t)+1)*2)^d := step_of_exp_bound d h₂
      _ ≤ (2^(B₂+a))^d := Nat.pow_le_pow_left h₂a _
      _ = 2^(d*(B₂+a)) := by rw [← pow_mul, Nat.mul_comm (B₂+a) d]
  have ha : d*(B₂+a)+2 ≤ t := by
    have hd : d+d+1 ≤ a := by dsimp [a]; omega
    have hb : B₂ ≤ a := by dsimp [a]; omega
    have ha₂ : 2 ≤ a := by dsimp [a]; omega
    have ha₄ : 4 ≤ a := by dsimp [a]; omega
    calc
      d*(B₂+a)+2 ≤ d*(a+a)+a :=
        Nat.add_le_add (Nat.mul_le_mul_left d (Nat.add_le_add_right hb _)) ha₂
      _ = (d+d+1)*a := by ring
      _ ≤ a*a := Nat.mul_le_mul_right a hd
      _ ≤ t := square_le_two_pow ha₄
  refine ⟨R,?_⟩
  let n := d*(B₂+a)
  have hplus : 2^n+3 ≤ 2^(n+2) := by
    have hpos : 0 < 2^n := by positivity
    rw [pow_add]
    change 2^n+3 ≤ 2^n*4
    omega
  calc
    compressedRadius d (M R) ≤ 2^n+3 := Nat.add_le_add_right h₃ _
    _ ≤ 2^(n+2) := hplus
    _ ≤ R := Nat.pow_le_pow_right (by decide) ha

theorem bitPalette_mono {d e p q : ℕ} (hd : d ≤ e) (hp : p ≤ q) :
    bitPalette d p ≤ bitPalette e q := by
  unfold bitPalette binaryWidth
  exact (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right 2 (Nat.add_le_add_right (Nat.clog_mono_right 2 hp) 1)) d).trans
    (Nat.pow_le_pow_right (by positivity) hd)

theorem localRadius_mono {d e p q : ℕ} (hd : d ≤ e) (hp : p ≤ q) :
    localRadius d p ≤ localRadius e q := by
  unfold localRadius compressedRadius
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (bitPalette_mono hd (bitPalette_mono hd (bitPalette_mono hd (bitPalette_mono hd hp)))) 3) 1

open MetabelianHyperfinite.PaletteScale (tripleExp)

private theorem bitPalette_tripleExp_bound {m L : ℕ} (d : ℕ) (hm : m ≤ tripleExp L) :
    bitPalette d m ≤ 2^(2^(d+L+2)) := by
  have hsum : 2^L + 2 ≤ (2 : ℕ)^(L+2) := by
    have hpos : 1 ≤ (2 : ℕ)^L := Nat.one_le_pow _ _ (by decide)
    rw [pow_add]
    omega
  have hmul : d*(2^L+2) ≤ (2 : ℕ)^(d+L+2) := by
    calc
      _ ≤ 2^d*2^(L+2) := Nat.mul_le_mul ((Nat.le_succ d).trans (n_le_two_pow d)) hsum
      _ = _ := by rw [← pow_add, Nat.add_assoc]
  calc
    bitPalette d m ≤ ((2^(2^L)+1)*2)^d := step_of_exp_bound d hm
    _ ≤ (2^(2^L+2))^d := Nat.pow_le_pow_left (twice_power_succ (2^L)) _
    _ = 2^(d*(2^L+2)) := by rw [← pow_mul, Nat.mul_comm (2^L+2) d]
    _ ≤ 2^(2^(d+L+2)) := Nat.pow_le_pow_right (by decide) hmul

/-- The four-round rule has a radius leaving any prescribed margin when the
input palette is bounded by a triple exponential. -/
theorem exists_radius_for_triple_exp (d b margin : ℕ) (M : ℕ → ℕ)
    (hM : ∀ R, M R ≤ tripleExp (b*(R+1))) :
    ∃ R, margin + localRadius d (M R) ≤ R := by
  obtain ⟨N, hN⟩ := exists_radius_for_double_exp d (b*(margin+2)+d+2)
    (fun n => bitPalette d (M (n+margin+1))) (by
      intro n
      let L := b*(n+margin+1+1)
      have hn : 1 ≤ n+1 := by omega
      have hbound : d+L+2 ≤ (b*(margin+2)+d+2)*(n+1) := by
        dsimp [L]
        have hnm : n+margin+1+1 ≤ (margin+2)*(n+1) := by
          rw [Nat.mul_add, mul_one]
          have hmul : n ≤ (margin+2)*n := by
            simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ margin+2 by omega)
          omega
        calc
          _ = b*(n+margin+1+1)+(d+2) := by ring
          _ ≤ b*((margin+2)*(n+1))+(d+2)*(n+1) := Nat.add_le_add
            (Nat.mul_le_mul_left b hnm) (by
              simpa only [mul_one] using Nat.mul_le_mul_left (d+2) hn)
          _ = _ := by ring
      exact (bitPalette_tripleExp_bound d (hM (n+margin+1))).trans
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hbound)))
  refine ⟨N+margin+1, ?_⟩
  rw [localRadius]
  omega

end LocalHirschHyperfinite.FiniteNeighborColoring
