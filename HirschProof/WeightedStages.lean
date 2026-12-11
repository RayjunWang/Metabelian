import HirschProof.CostWalk
import HirschProof.NearGeometry

set_option autoImplicit false

namespace LocalHirschHyperfinite
open Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

def SymmetricMoves (A : Finset G) : Prop := ∀ ⦃g : G⦄, g ∈ A → g⁻¹ ∈ A

def unitStep (A : Finset G) (a : ℕ) (x y : X) : Prop :=
  a = 1 ∧ ∃ g ∈ A, g • x = y

theorem measurableSet_unitStep [MeasurableSpace X] [MeasurableEq X] [Countable G]
    (A : Finset G) (hact : ∀ g : G, Measurable (fun x : X => g • x)) (a : ℕ) :
    MeasurableSet {p : X×X | unitStep A a p.1 p.2} := by
  have heq : {p : X×X | unitStep A a p.1 p.2} =
      ⋃ g : ↑A, {p : X×X | a = 1 ∧ g.val • p.1 = p.2} := by
    ext p
    simp only [mem_setOf_eq,mem_iUnion,unitStep]
    constructor
    · rintro ⟨ha,g,hg,hgp⟩
      exact ⟨⟨g,hg⟩,ha,hgp⟩
    · rintro ⟨g,ha,hg⟩
      exact ⟨ha,g.val,g.property,hg⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro g
  by_cases ha : a = 1
  · simpa [ha] using measurableSet_eq_fun ((hact g.val).comp measurable_fst)
      (measurable_snd : Measurable (Prod.snd : X×X → X))
  · simp [ha]

variable [MeasurableSpace X] [MeasurableEq X] [Countable G]

/-- Ordinary word orbit metric for a finite symmetric set of generators. -/
noncomputable def wordNear (A : Finset G) (hA : SymmetricMoves A)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) : BorelNear X :=
  actionPathNear A (unitStep A) hact
    (fun ⟨e,h⟩ => ⟨by omega,h⟩)
    (by
      rintro a x y ⟨ha,g,hg,rfl⟩
      exact ⟨ha,g⁻¹,hA hg,inv_smul_smul g x⟩)
    (measurableSet_unitStep A hact)

theorem wordNear_iff_costWalk (A : Finset G) (hA : SymmetricMoves A)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (r : ℕ) (x y : X) :
    (wordNear A hA hact).near r x y ↔ ∃ a ≤ r, CostWalk (unitStep A) x y a := Iff.rfl

theorem wordNear_generator (A : Finset G) (hA : SymmetricMoves A)
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) {g : G} (hg : g ∈ A) (x : X) :
    (wordNear A hA hact).near 1 x (g • x) :=
  ⟨1,le_rfl,CostWalk.single ⟨rfl,g,hg,rfl⟩⟩

/-- All edges from stages below n, retaining their original costs.
Any admissible core membership can witness a cost. Taking the least cost
recovers the weighted path metric of the manuscript. -/
def stageStep (S : ℕ → Finset G) (K : ℕ → ℕ → Set X) (n a : ℕ) (x y : X) : Prop :=
  ∃ i < n, ∃ g ∈ S i, ∃ j : ℕ, a = j+1 ∧ g • x = y ∧ x ∈ K i j ∧ y ∈ K i j

theorem stageStep_mono {S : ℕ → Finset G} {K : ℕ → ℕ → Set X} {m n : ℕ} (hmn : m ≤ n) :
    ∀ a x y, stageStep S K m a x y → stageStep S K n a x y := by
  rintro a x y ⟨i,hi,g,hg,j,hj,hxy,hx,hy⟩
  exact ⟨i,hi.trans_le hmn,g,hg,j,hj,hxy,hx,hy⟩

theorem measurableSet_stageStep (S : ℕ → Finset G) (K : ℕ → ℕ → Set X)
    (hK : ∀ i j, MeasurableSet (K i j))
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (n a : ℕ) :
    MeasurableSet {p : X×X | stageStep S K n a p.1 p.2} := by
  have hset : {p : X×X | stageStep S K n a p.1 p.2} =
      ⋃ i : ℕ, ⋃ g : ↑(S i), ⋃ j : ℕ,
        {p : X×X | (i < n ∧ a = j+1) ∧
          (g.val • p.1 = p.2 ∧ p.1 ∈ K i j ∧ p.2 ∈ K i j)} := by
    ext p
    simp only [mem_iUnion,mem_setOf_eq,stageStep]
    constructor
    · rintro ⟨i,hi,g,hg,j,ha,he,hx,hy⟩
      exact ⟨i,⟨g,hg⟩,j,⟨hi,ha⟩,he,hx,hy⟩
    · rintro ⟨i,g,j,⟨hi,ha⟩,he,hx,hy⟩
      exact ⟨i,hi,g.val,g.property,j,ha,he,hx,hy⟩
  rw [hset]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun g =>
    MeasurableSet.iUnion fun j => ?_
  by_cases h : i < n ∧ a = j+1
  · simp only [h,true_and]
    exact (measurableSet_eq_fun ((hact g.val).comp measurable_fst) measurable_snd).inter
      (((hK i j).preimage measurable_fst).inter ((hK i j).preimage measurable_snd))
  · simp [h]

noncomputable def stageNear (S : ℕ → Finset G) (K : ℕ → ℕ → Set X)
    (hS : Monotone S) (hsymm : ∀ n, SymmetricMoves (S n))
    (hK : ∀ n j, MeasurableSet (K n j))
    (hact : ∀ g : G, Measurable (fun x : X => g • x)) (n : ℕ) : BorelNear X :=
  actionPathNear (S n) (stageStep S K n) hact
    (by
      rintro a x y ⟨i,hi,g,hg,j,rfl,hxy,_,_⟩
      exact ⟨Nat.succ_pos _,g,hS hi.le hg,hxy⟩)
    (by
      rintro a x y ⟨i,hi,g,hg,j,hj,rfl,hx,hy⟩
      exact ⟨i,hi,g⁻¹,hsymm i hg,j,hj,inv_smul_smul g x,hy,hx⟩)
    (measurableSet_stageStep S K hK hact n)

section Stage
variable (S : ℕ → Finset G) (K : ℕ → ℕ → Set X)
variable (hS : Monotone S) (hsymm : ∀ n, SymmetricMoves (S n))
variable (hK : ∀ n j, MeasurableSet (K n j))
variable (hact : ∀ g : G, Measurable (fun x : X => g • x))

local notation "rho" => stageNear S K hS hsymm hK hact
local notation "phys" => fun n => wordNear (S n) (hsymm n) hact

theorem stageNear_iff_costWalk (n r : ℕ) (x y : X) :
    (rho n).near r x y ↔ ∃ a ≤ r, CostWalk (stageStep S K n) x y a := Iff.rfl

theorem stageNear_compatible {m n : ℕ} (hmn : m ≤ n) {r : ℕ} {x y : X}
    (h : (rho m).near r x y) : (rho n).near r x y := by
  obtain ⟨a,ha,p⟩ := h
  exact ⟨a,ha,p.mono (stageStep_mono hmn)⟩

include hS in
theorem stageStep_phys {i n a : ℕ} (hin : i ≤ n) {x y : X}
    (h : stageStep S K (i+1) a x y) : (phys n).near a x y := by
  obtain ⟨k,hk,g,hg,j,rfl,rfl,_,_⟩ := h
  exact (phys n).mono (Nat.succ_le_succ (Nat.zero_le j))
    (wordNear_generator (S n) (hsymm n) hact (hS (by omega) hg) x)

include hS in
theorem costWalk_phys {i n a : ℕ} (hin : i ≤ n) {x y : X}
    (h : CostWalk (stageStep S K (i+1)) x y a) : (phys n).near a x y := by
  induction h with
  | nil => exact (phys n).refl _ _
  | cons e _ ih =>
    exact (phys n).triangle (stageStep_phys S K hS hsymm hact hin e) ih

theorem stageNear_phys {n r : ℕ} {x y : X} (h : (rho (n+1)).near r x y) :
    (phys n).near r x y := by
  obtain ⟨a,ha,p⟩ := h
  exact (phys n).mono ha (costWalk_phys S K hS hsymm hact le_rfl p)

include hS in
/-- A short path outside the new core neighborhood cannot use a new edge. -/
theorem costWalk_old_of_outside {n a r : ℕ} {x y : X}
    (hKm : Monotone (K n)) (p : CostWalk (stageStep S K (n+1)) x y a)
    (ha : a ≤ r) (hx : x ∉ (phys n).thicken (K n r) r) :
    CostWalk (stageStep S K n) x y a := by
  induction p generalizing r with
  | nil => exact .nil _
  | @cons x y z a b he p ih =>
    have heold : stageStep S K n a x y := by
      obtain ⟨i,hi,g,hg,j,hj,hxy,hxj,hyj⟩ := he
      have hne : i ≠ n := by
        intro h
        subst i
        exact hx ⟨x,hKm (by omega) hxj,(phys n).refl _ _⟩
      exact ⟨i,by omega,g,hg,j,hj,hxy,hxj,hyj⟩
    have hy : y ∉ (phys n).thicken (K n (r-a)) (r-a) := by
      rintro ⟨u,hu,hyu⟩
      have hxu := (phys n).triangle (stageStep_phys S K hS hsymm hact le_rfl he) hyu
      exact hx ⟨u,hKm (Nat.sub_le _ _) hu,(phys n).mono (by omega) hxu⟩
    exact .cons heold (ih (by omega) hy)

theorem stageNear_old_of_outside {n r : ℕ} {x y : X}
    (hKm : Monotone (K n)) (h : (rho (n+1)).near r x y)
    (hx : x ∉ (phys n).thicken (K n r) r) : (rho n).near r x y := by
  obtain ⟨a,ha,p⟩ := h
  exact ⟨a,ha,costWalk_old_of_outside S K hS hsymm hact hKm p ha hx⟩

theorem stageNear_zero (r : ℕ) {x y : X} (h : (rho 0).near r x y) : x = y := by
  obtain ⟨a,_,p⟩ := h
  cases p with
  | nil => rfl
  | cons he _ =>
    obtain ⟨i,hi,_⟩ := he
    exact (Nat.not_lt_zero i hi).elim

end Stage

end LocalHirschHyperfinite
