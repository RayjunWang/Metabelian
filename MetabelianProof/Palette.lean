import MetabelianProof.PaletteStep
import MetabelianProof.PaletteScale

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace MetabelianHyperfinite

open PaletteWord PaletteBox PaletteStep PaletteScale

variable {G X : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X]
  (A : Subgroup G) [A.Normal] [IsMulCommutative A] (L : ProperIntegerLength G) (S : Finset G)

private theorem hasColor_bounded
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (K step : ℕ) (hstep : 1 ≤ step)
    (hSlen : ∀ s ∈ S, 2*L.len s ≤ step)
    (hK : ∀ R, (generators A L R).card ≤ K^(R+1)) (R M : ℕ) :
    HasColor (X := X) A L S R M (palette K step S.card R) := by
  classical
  let r (i : ℕ) := R+i*step
  let u (i : ℕ) := 4^i*M
  let p (i : ℕ) := palette K step S.card (r i)
  have pull (i : ℕ) : HasColor (X := X) A L S (r i) (u i) (p i) →
      HasColor (X := X) A L S R M (palette K step S.card R) := by
    induction i with
    | zero =>
      intro h
      simpa only [r,u,p,Nat.zero_mul,add_zero,pow_zero,one_mul] using h
    | succ i ih =>
      intro h
      apply ih
      have hr : r (i+1) = r i + step := by simp [r,add_mul,Nat.add_assoc]
      have hu : u (i+1) = 4*u i := by simp [u,pow_succ,mul_left_comm,mul_comm]
      have hT (s : G) (hs : s ∈ S) : r i + 2*L.len s ≤ r (i+1) := by
        rw [hr]
        exact Nat.add_le_add_left (hSlen s hs) _
      have hLower := colors_step A L S hT (show HasColor (X := X) A L S (r (i+1)) (4*u i) (p (i+1)) by
        rwa [←hu])
      apply colors_mono A L S ?_ hLower
      have hcard := hK (r (i+1))
      rw [hr] at hcard
      simpa only [p,hr,Nat.add_assoc] using palette_step (S := S.card) hcard
  let i := M
  have hi : i ≤ r i := by
    have hmul := Nat.mul_le_mul_left i hstep
    simp only [mul_one] at hmul
    exact hmul.trans (Nat.le_add_left _ _)
  have hMi : M ≤ (2 : ℕ)^i := (Nat.lt_two_pow_self : M < 2^M).le
  have hcard := palette_start (S:=S.card) (step:=step) (hK (r i)) hi hMi
  exact pull i (colors_mono A L S hcard (colors_start A L S hS (r i) (u i)))

private theorem coloring_words {R M p : ℕ} (hCol : HasColor (X := X) A L S R M p) :
    ∃ c : X → Fin p, Measurable c ∧
      ∀ (x : X) (s : G), s ∈ S → ¬ moveRel (A : Set G) x (s • x) →
        ∀ a ∈ horizontalWordBall A L R M, ∀ b ∈ horizontalWordBall A L R M,
          c x ≠ c (b • (s • (a • x))) := by
  obtain ⟨c,hm,hc⟩ := hCol
  refine ⟨c,hm,?_⟩
  intro x s hs hbad a ha b hb
  have ha' := word_into_ambient A L ((word_horizontal A L R M a).mpr ha)
  have hb' := word_into_ambient A L ((word_horizontal A L R M b).mpr hb)
  have hfa := ambient_mem_subgroup A L ha'
  have hfb := ambient_mem_subgroup A L hb'
  have hg : b*s*a ∈ moves A L S R M :=
    (moves_mem A L S).mpr ⟨a,b,s,ha',hb',hs,rfl⟩
  have hbad' : ¬ moveRel (A : Set G) x ((b*s*a) • x) := by
    rintro ⟨g,hg,hgx⟩
    have haN : s*a⁻¹*s⁻¹ ∈ A :=
      Subgroup.Normal.conj_mem inferInstance _ (A.inv_mem hfa) s
    apply hbad
    refine ⟨(s*a⁻¹*s⁻¹)*b⁻¹*g,A.mul_mem (A.mul_mem haN (A.inv_mem hfb)) hg,?_⟩
    rw [mul_smul _ g, hgx, ←mul_smul]
    simp [mul_assoc]
  simpa only [mul_smul] using hc x (b*s*a) hg hbad'

/-- The horizontal palette can be bounded by a triple exponential in the
original horizontal generator radius. This estimate is independent of the
horizontal word radius. -/
theorem horizontalPaletteExplicit (hS : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ R M : ℕ, ∃ c : X → Fin (tripleExp (C*(R+1))),
      Measurable c ∧
        ∀ (x : X) (s : G), s ∈ S → ¬ moveRel (A : Set G) x (s • x) →
          ∀ a ∈ horizontalWordBall A L R M, ∀ b ∈ horizontalWordBall A L R M,
            c x ≠ c (b • (s • (a • x))) := by
  classical
  obtain ⟨K,_,hK⟩ := generators_card A L
  let step := 1+2*S.sup L.len
  have hstep : 1 ≤ step := by unfold step; omega
  have hSlen (s : G) (hs : s ∈ S) : 2*L.len s ≤ step := by
    have h := Nat.mul_le_mul_left 2 (Finset.le_sup (f := L.len) hs)
    unfold step
    omega
  refine ⟨slope K step S.card,by unfold slope; omega,fun R M => ?_⟩
  exact coloring_words A L S (hasColor_bounded A L S hS K step hstep hSlen hK R M)

/-- Lemma 3.1 of the manuscript. A horizontal word-radius change requires no
increase in the palette. -/
theorem horizontalPalette (G X : Type*) [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] [IsMulCommutative (G ⧸ A)]
    (L : ProperIntegerLength G) (S : Finset G) (_hS₁ : 1 ∈ S)
    (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∃ (K : ℕ) (p : ℕ → ℕ), ∀ R : ℕ, 1 ≤ R →
      1 ≤ p R ∧ logStar (p R) ≤ K * (1 + logStar (R + 1)) ∧
      ∀ M : ℕ, 1 ≤ M →
        ∃ c : X → Fin (p R), Measurable c ∧
          ∀ (x : X) (s : G), s ∈ S → ¬ moveRel (A : Set G) x (s • x) →
            ∀ a ∈ horizontalWordBall A L R M, ∀ b ∈ horizontalWordBall A L R M,
              c x ≠ c (b • (s • (a • x))) := by
  classical
  obtain ⟨K,_,hK⟩ := generators_card A L
  let step := 1+2*S.sup L.len
  have hstep : 1 ≤ step := by unfold step; omega
  have hSlen (s : G) (hs : s ∈ S) : 2*L.len s ≤ step := by
    have h := Nat.mul_le_mul_left 2 (Finset.le_sup (f := L.len) hs)
    unfold step
    omega
  refine ⟨slope K step S.card+3,palette K step S.card,fun R _ =>
    ⟨palette_pos K step S.card R,palette_logStar K step S.card R,fun M _ => ?_⟩⟩
  exact coloring_words A L S (hasColor_bounded A L S hSinv K step hstep hSlen hK R M)

end MetabelianHyperfinite
