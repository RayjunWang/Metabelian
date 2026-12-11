import MetabelianProof.CoreRelations
import MetabelianProof.RecursiveCharges

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

variable {X : Type*}

theorem pow_append {R : X → X → Prop} {i j : ℕ} {x y z : X}
    (hxy : RelPow R i x y) (hyz : RelPow R j y z) : RelPow R (i + j) x z := by
  induction j generalizing z with
  | zero =>
    change y = z at hyz
    subst z
    simpa using hxy
  | succ j ih =>
    obtain ⟨t, ht, htz⟩ := hyz
    exact ⟨t, ih ht, htz⟩

theorem pow_refl {R : X → X → Prop} (hR : ∀ x, R x x) (n : ℕ) (x : X) :
    RelPow R n x x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨x, ih, hR x⟩

theorem pow_mono {R : X → X → Prop} (hR : ∀ x, R x x) {i j : ℕ} (h : i ≤ j) :
    RelPow R i ≤ RelPow R j := by
  intro x y hxy
  induction h with
  | refl => exact hxy
  | @step j _ ih => exact ⟨y, ih, hR y⟩

theorem pow_map {R S : X → X → Prop} (h : R ≤ S) (n : ℕ) :
    RelPow R n ≤ RelPow S n := by
  intro x y hxy
  induction n generalizing y with
  | zero => exact hxy
  | succ n ih =>
    obtain ⟨z, h₁, h₂⟩ := hxy
    exact ⟨z, ih _ h₁, h _ _ h₂⟩

theorem pow_one {R : X → X → Prop} {x y : X} (h : R x y) : RelPow R 1 x y :=
  ⟨x, rfl, h⟩

theorem pow_reverse {R : X → X → Prop} (hR : ∀ ⦃x y⦄, R x y → R y x)
    {n : ℕ} {x y : X} (hxy : RelPow R n x y) : RelPow R n y x := by
  induction n generalizing y with
  | zero => exact Eq.symm hxy
  | succ n ih =>
    obtain ⟨z, h₁, h₂⟩ := hxy
    simpa only [Nat.one_add] using pow_append (pow_one (hR h₂)) (ih h₁)

/-- The moves available during one trial. -/
def hop (B : X → X → Prop) {c : ℕ} (R : Fin c → Row X) (x y : X) : Prop :=
  B x y ∨ ∃ j, (R j).rel x y

theorem hop_refl {B : X → X → Prop} (hB : ∀ x, B x x) {c : ℕ} (R : Fin c → Row X) :
    ∀ x, hop B R x x := fun x => Or.inl (hB x)

theorem hop_symm {B : X → X → Prop} (hB : ∀ ⦃x y⦄, B x y → B y x)
    {c : ℕ} (R : Fin c → Row X) : ∀ ⦃x y⦄, hop B R x y → hop B R y x := by
  intro x y h
  rcases h with h | ⟨j, h⟩
  · exact Or.inl (hB h)
  · exact Or.inr ⟨j, (R j).symm h⟩

theorem wave_trace (B : X → X → Prop) {c : ℕ} (R : Fin c → Row X)
    (S : Fin c → X → X → Prop) (j : Fin c) (i : ℕ) {p x : X}
    (h : wave B (R j) (S j) i p x) :
    ∃ z, S j p z ∧ RelPow (hop B R) (2 * i + 1) z x := by
  induction i generalizing x with
  | zero =>
    obtain ⟨z, hz, hr⟩ := h
    exact ⟨z, hz, pow_one (Or.inr ⟨j, hr⟩)⟩
  | succ i ih =>
    obtain ⟨z, t, hz, hb, hr⟩ := h
    obtain ⟨v, hv, hvz⟩ := ih hz
    refine ⟨v, hv, ?_⟩
    have h' : RelPow (hop B R) ((2 * i + 1) + 1 + 1) v x :=
      ⟨t, ⟨z, hvz, Or.inl hb⟩, Or.inr ⟨j, hr⟩⟩
    rwa [show (2 * i + 1) + 1 + 1 = 2 * (i + 1) + 1 by omega] at h'

section Cells

variable {G : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

def rowOfCell (F : CellFamily G X) : Row X := ⟨F.rel, F.symm, F.trans⟩

theorem rowOfCell_assigned (F : CellFamily G X) (x : X) :
    (rowOfCell F).assigned x ↔ x ∈ F.support :=
  ⟨fun h => (F.endpoints_mem h).1, fun h => F.refl h⟩

def finSeed {c : ℕ} (F : Fin c → CellFamily G X) (Z : Set X) (j : Fin c) (p z : X) : Prop :=
  (F j).rel p z ∧ z ∈ Z

/-- Separation in the trial test makes each family of waves coherent. -/
theorem coherent_of_cellSeparation
    {B : X → X → Prop} (hB : ∀ x, B x x) (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {c : ℕ} (R : Fin c → Row X) (F : Fin c → CellFamily G X) (Z : Set X)
    (r : ℕ) (hSep : ∀ j, (F j).Separated (RelPow (hop B R) (2 * r + 2)))
    (j : Fin c) (i : ℕ) (hi : 2 * i + 1 ≤ r) :
    Coherent (wave B (R j) (finSeed F Z j) i) := by
  intro p q x hp hq y
  obtain ⟨u, ⟨hpu, _⟩, hux⟩ := wave_trace B R (finSeed F Z) j i hp
  obtain ⟨v, ⟨hqv, _⟩, hvx⟩ := wave_trace B R (finSeed F Z) j i hq
  have huv : (F j).rel u v := hSep j ((F j).endpoints_mem hpu).2
    ((F j).endpoints_mem hqv).2
    (pow_mono (hop_refl hB R) (by omega)
      u v (pow_append hux (pow_reverse (hop_symm hSym R) hvx)))
  have hpq : (F j).rel p q := (F j).trans hpu ((F j).trans huv ((F j).symm hqv))
  refine wave_seed_congr B (R j) (finSeed F Z j) ?_ i y
  intro z
  exact ⟨fun h => ⟨(F j).trans ((F j).symm hpq) h.1, h.2⟩,
    fun h => ⟨(F j).trans hpq h.1, h.2⟩⟩

/-- Realize a trial from its first cell families and an eligible set. The
eligibility radius is large enough to insert the next carrier saturation. -/
def trialOfCells {B : X → X → Prop} (hB : ∀ x, B x x)
    (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {c q : ℕ} (r : ℕ) (hr : 2 * q + 1 ≤ r)
    (R : Fin c → Row X) (F : Fin c → CellFamily G X) (Z : Set X)
    (hSep : ∀ j, (F j).Separated (RelPow (hop B R) (2 * r + 2)))
    (hZ : ∀ z ∈ Z, ∀ x, RelPow (hop B R) r z x → ∀ j, (R j).assigned x) :
    Trial B c q where
  carrier := R
  seed := finSeed F Z
  coherent := fun j i hi =>
    coherent_of_cellSeparation hB hSym R F Z r hSep j i (by omega)
  neighbor_assigned := by
    intro j i hi p x y hx hxy
    obtain ⟨z, hz, hzx⟩ := wave_trace B R (finSeed F Z) j i hx
    have hzY : RelPow (hop B R) ((2 * i + 1) + 1) z y := ⟨x, hzx, Or.inl hxy⟩
    exact hZ z hz.2 y (pow_mono (hop_refl hB R) (by omega) _ _ hzY) j

theorem seed_covered {B : X → X → Prop} {c : ℕ} (R : Fin c → Row X)
    (F : Fin c → CellFamily G X) (Z : Set X) {j : Fin c} {x : X}
    (hZ : x ∈ Z) (hF : x ∈ (F j).support) (hR : (R j).assigned x) :
    wave B (R j) (finSeed F Z j) 0 x x :=
  ⟨x, ⟨(F j).refl hF, hZ⟩, hR⟩

/-- A pair in one wave column admits a move path into the old cell and
back out. This records the actual labels available to the new row. -/
theorem wave_pair_path {B : X → X → Prop} (hB : ∀ x, B x x)
    (hSym : ∀ ⦃x y⦄, B x y → B y x)
    {c : ℕ} (R : Fin c → Row X) (F : Fin c → CellFamily G X) (Z : Set X)
    {j : Fin c} {i r : ℕ} (hri : 2 * i + 1 ≤ r) {p x y : X}
    (hx : wave B (R j) (finSeed F Z j) i p x)
    (hy : wave B (R j) (finSeed F Z j) i p y) :
    RelComp (RelPow (hop B R) r) (RelComp (F j).rel (RelPow (hop B R) r)) x y := by
  obtain ⟨u, hpu, hux⟩ := wave_trace B R (finSeed F Z) j i hx
  obtain ⟨v, hpv, hvy⟩ := wave_trace B R (finSeed F Z) j i hy
  exact ⟨u, pow_mono (hop_refl hB R) hri _ _ (pow_reverse (hop_symm hSym R) hux),
    v, (F j).trans ((F j).symm hpu.1) hpv.1, pow_mono (hop_refl hB R) hri _ _ hvy⟩

end Cells
end MetabelianHyperfinite.Recursive
