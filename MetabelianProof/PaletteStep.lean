import MetabelianProof.PaletteCenters
import MetabelianProof.PaletteDistinct
import MetabelianProof.PaletteLattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace MetabelianHyperfinite.PaletteStep

open LocalHirschHyperfinite.FiniteNeighborColoring
open PaletteBox
open scoped Pointwise

variable {G X : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X]
  (A : Subgroup G) [IsMulCommutative A] (L : ProperIntegerLength G) (S : Finset G)

def moves (R u : ℕ) : Finset G := by
  classical
  exact ambient A L R u * S * ambient A L R u

theorem moves_mem {R u : ℕ} {g : G} :
    g ∈ moves A L S R u ↔
      ∃ (a b s : G), a ∈ ambient A L R u ∧ b ∈ ambient A L R u ∧ s ∈ S ∧ b*s*a = g := by
  classical
  constructor
  · intro h
    obtain ⟨t,ht,a,ha,rfl⟩ := Finset.mem_mul.mp h
    obtain ⟨b,hb,s,hs,rfl⟩ := Finset.mem_mul.mp ht
    exact ⟨a,b,s,ha,hb,hs,rfl⟩
  · rintro ⟨a,b,s,ha,hb,hs,rfl⟩
    exact Finset.mem_mul.mpr ⟨b*s,Finset.mem_mul.mpr ⟨b,hb,s,hs,rfl⟩,a,ha,rfl⟩

theorem moves_inv (hS : ∀ s ∈ S, s⁻¹ ∈ S) {R u : ℕ} {g : G}
    (hg : g ∈ moves A L S R u) : g⁻¹ ∈ moves A L S R u := by
  obtain ⟨a,b,s,ha,hb,hs,rfl⟩ := (moves_mem A L S).mp hg
  exact (moves_mem A L S).mpr ⟨b⁻¹,a⁻¹,s⁻¹,ambient_inv A L hb,ambient_inv A L ha,hS s hs,
    by simp [mul_assoc]⟩

theorem moves_card (R u : ℕ) :
    (moves A L S R u).card ≤ S.card * (2*u+1)^(2*(PaletteWord.generators A L R).card) := by
  classical
  let B := ambient A L R u
  let d := (PaletteWord.generators A L R).card
  let k := (2*u+1)^d
  have hB : B.card ≤ k := ambient_card A L R u
  calc
    (moves A L S R u).card ≤ (B*S).card * B.card := Finset.card_mul_le
    _ ≤ (B.card*S.card) * B.card :=
      Nat.mul_le_mul_right _ Finset.card_mul_le
    _ ≤ (k*S.card) * k := Nat.mul_le_mul (Nat.mul_le_mul_right _ hB) hB
    _ = S.card*(2*u+1)^(2*d) := by
      rw [mul_comm 2 d, pow_mul]
      simp only [pow_two,k]
      ac_rfl

private theorem orbitRel_symm {x y : X} (hxy : moveRel (A : Set G) x y) :
    moveRel (A : Set G) y x := by
  obtain ⟨a,ha,rfl⟩ := hxy
  exact ⟨a⁻¹,A.inv_mem ha,inv_smul_smul _ _⟩

private theorem orbitRel_trans {x y z : X} (hxy : moveRel (A : Set G) x y)
    (hyz : moveRel (A : Set G) y z) : moveRel (A : Set G) x z := by
  obtain ⟨a,ha,rfl⟩ := hxy
  obtain ⟨b,hb,rfl⟩ := hyz
  exact ⟨b*a,A.mul_mem hb ha,mul_smul _ _ _⟩

private theorem orbitRel_refl (x : X) : moveRel (A : Set G) x x :=
  ⟨1,A.one_mem,one_smul _ _⟩

private theorem measurable_horizontal (g : G) :
    MeasurableSet {x : X | moveRel (A : Set G) x (g • x)} := by
  have h : {x : X | moveRel (A : Set G) x (g • x)} =
      ⋃ a : A, {x : X | (a : G) • x = g • x} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,moveRel]
    constructor
    · rintro ⟨a,ha,he⟩
      exact ⟨⟨a,ha⟩,he⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,a.property,ha⟩
  rw [h]
  exact MeasurableSet.iUnion fun a =>
    measurableSet_eq_fun (measurable_const_smul _) (measurable_const_smul _)

def enumeration (R u : ℕ) : Fin (moves A L S R u).card ≃ ↥(moves A L S R u) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (moves A L S R u))).symm

/-- The box-move graph, ignoring all moves within a horizontal orbit. -/
def edge (R u : ℕ) (i : Fin (moves A L S R u).card) (x : X) : X := by
  classical
  let g := (enumeration A L S R u i).val
  exact if moveRel (A : Set G) x (g • x) then x else g • x

theorem edge_measurable (R u : ℕ) (i : Fin (moves A L S R u).card) :
    Measurable (edge (X := X) A L S R u i) := by
  classical
  exact (measurable_id : Measurable (id : X → X)).piecewise
    (measurable_horizontal A _) (measurable_const_smul _)

theorem edge_symm (hS : ∀ s ∈ S, s⁻¹ ∈ S) (R u : ℕ) :
    Symmetric (edge (X := X) A L S R u) := by
  classical
  intro i x h
  let e := enumeration A L S R u
  let g := (e i).val
  have hg : g ∈ moves A L S R u := (e i).property
  have hbad : ¬ moveRel (A : Set G) x (g • x) := by
    intro h'
    exact h (by change (if moveRel (A : Set G) x (g • x) then x else g • x) = x
                rw [if_pos h'])
  let j := e.symm ⟨g⁻¹,moves_inv A L S hS hg⟩
  refine ⟨j,?_⟩
  have hxy : edge A L S R u i x = g • x := by
    change (if moveRel (A : Set G) x (g • x) then x else g • x) = g • x
    rw [if_neg hbad]
  have hj : (e j).val = g⁻¹ := congrArg Subtype.val (e.apply_symm_apply _)
  have hbad' : ¬ moveRel (A : Set G) (g • x) (g⁻¹ • (g • x)) := by
    intro h'
    rw [inv_smul_smul] at h'
    exact hbad (orbitRel_symm A h')
  rw [hxy]
  change (if moveRel (A : Set G) (g • x) ((e j).val • (g • x)) then g • x
    else (e j).val • (g • x)) = x
  rw [hj,if_neg hbad',inv_smul_smul]

/-- Existence of a measurable finite coloring of the box-move graph. -/
def HasColor (R u p : ℕ) : Prop :=
  ∃ c : X → Fin p, Measurable c ∧
    ∀ (x : X) (g : G), g ∈ moves A L S R u →
      ¬ moveRel (A : Set G) x (g • x) → c x ≠ c (g • x)

theorem proper_iff (R u p : ℕ) (c : X → Fin p) :
    Proper (edge A L S R u) c ↔
      ∀ (x : X) (g : G), g ∈ moves A L S R u →
        ¬ moveRel (A : Set G) x (g • x) → c x ≠ c (g • x) := by
  classical
  constructor
  · intro hp x g hg hi
    let e := enumeration A L S R u
    let i := e.symm ⟨g,hg⟩
    have hh : edge A L S R u i x = g • x := by
      change (if moveRel (A : Set G) x ((e i).val • x) then x else (e i).val • x) = g • x
      rw [show (e i).val = g from congrArg Subtype.val (e.apply_symm_apply _),if_neg hi]
    have hx : g • x ≠ x := fun he => hi (he.symm ▸ orbitRel_refl A x)
    exact hh ▸ hp i x (hh.symm ▸ hx)
  · intro hp i x hi
    let g := (enumeration A L S R u i).val
    have hg : g ∈ moves A L S R u := (enumeration A L S R u i).property
    have hbad : ¬ moveRel (A : Set G) x (g • x) := by
      intro h
      exact hi (by change (if moveRel (A : Set G) x (g • x) then x else g • x) = x; rw [if_pos h])
    change c x ≠ c (if moveRel (A : Set G) x (g • x) then x else g • x)
    rw [if_neg hbad]
    exact hp x g hg hbad

theorem colors_mono {R u p p' : ℕ} (hpp' : p ≤ p') :
    HasColor (X := X) A L S R u p → HasColor (X := X) A L S R u p' := by
  rintro ⟨c,hm,hc⟩
  refine ⟨fun x => (c x).castLE hpp', (measurable_of_countable (Fin.castLE hpp')).comp hm,?_⟩
  exact fun x g hg hx he => hc x g hg hx (Fin.ext (congrArg (fun i : Fin p' => i.val) he))

theorem colors_start (hS : ∀ s ∈ S, s⁻¹ ∈ S) (R u : ℕ) :
    HasColor (X := X) A L S R u
      (1 + S.card * (2*u+1)^(2*(PaletteWord.generators A L R).card)) := by
  obtain ⟨c,hm,hc⟩ := exists_borel_greedy_coloring (edge (X := X) A L S R u)
    (edge_measurable (X := X) A L S R u) (edge_symm (X := X) A L S hS R u)
  have hcard : (moves A L S R u).card + 1 ≤
      1 + S.card * (2*u+1)^(2*(PaletteWord.generators A L R).card) := by
    have := moves_card A L S R u
    omega
  exact colors_mono A L S hcard ⟨c,hm,(proper_iff A L S _ _ _ c).mp hc⟩

private theorem horizontal_of_ambient {R u : ℕ} {x y : X}
    (h : moveRel (ambient A L R u : Set G) x y) : moveRel (A : Set G) x y := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,ambient_mem_subgroup A L hg,he⟩

variable [A.Normal]

private theorem centers_proper {R T u p : ℕ}
    (hT : ∀ s ∈ S, R + 2 * L.len s ≤ T)
    {c : X → X} (hc : ∀ x, moveRel (ambient A L T (2*u) : Set G) x (c x))
    {q : X → Fin p}
    (hq : ∀ (x : X) (g : G), g ∈ moves A L S T (4*u) →
      ¬ moveRel (A : Set G) x (g • x) → q x ≠ q (g • x)) :
    Proper (edge A L S R u) (fun x => q (c x)) := by
  apply (proper_iff A L S R u p _).mpr
  intro x g hg hbad
  obtain ⟨a,b,s,ha,hb,hs,rfl⟩ := (moves_mem A L S).mp hg
  let y : X := (b*s*a) • x
  obtain ⟨tx,htx,hcx⟩ := hc x
  obtain ⟨ty,hty,hcy⟩ := hc y
  have hRT : R ≤ T := (Nat.le_add_right _ _).trans (hT s hs)
  have ha' := ambient_generators_mono A L hRT ha
  have hb' := ambient_generators_mono A L hRT hb
  let g' := (ty*b)*s*(a*tx⁻¹)
  have hcard₁ : u+2*u ≤ 4*u := by omega
  have hcard₂ : 2*u+u ≤ 4*u := by omega
  have hg' : g' ∈ moves A L S T (4*u) :=
    (moves_mem A L S).mpr ⟨a*tx⁻¹,ty*b,s,
      ambient_mono A L hcard₁ (ambient_mul A L ha' (ambient_inv A L htx)),
      ambient_mono A L hcard₂ (ambient_mul A L hty hb'),hs,rfl⟩
  have hcy' : g' • c x = c y := by
    calc
      g' • c x = g' • (tx • x) := congrArg (fun z : X => g' • z) hcx.symm
      _ = (g' * tx) • x := (mul_smul _ _ _).symm
      _ = ty • y := by simp [g',y,mul_assoc,mul_smul]
      _ = c y := hcy
  have hbad' : ¬ moveRel (A : Set G) (c x) (g' • c x) := by
    rw [hcy']
    intro h
    exact hbad (orbitRel_trans A (horizontal_of_ambient A L (hc x))
      (orbitRel_trans A h (orbitRel_symm A (horizontal_of_ambient A L (hc y)))))
  change q (c x) ≠ q (c y)
  rw [← hcy']
  exact hq _ _ hg' hbad'

private theorem centers_card {R T u p : ℕ}
    (hT : ∀ s ∈ S, R + 2 * L.len s ≤ T)
    {c : X → X} (hc : ∀ x, moveRel (ambient A L T (2*u) : Set G) x (c x))
    (hSep : ∀ x y, moveRel (ambient A L T (2*u) : Set G) (c x) (c y) → c x = c y)
    (q : X → Fin p) (x : X) :
    (seenColors (q (c x)) (fun i => q (c (edge A L S R u i x)))).card
      ≤ S.card * 4^(PaletteWord.generators A L T).card := by
  classical
  let near (s : G) : Finset X :=
    ((ambient A L T (4*u)).image (fun g => g • (s • x))).filter (fun y => y ∈ Set.range c)
  have hnear (s : G) : (near s).card ≤ 4^(PaletteWord.generators A L T).card := by
    apply card_of_separated A L T u (s • x)
    · intro y hy
      obtain ⟨hy,_⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_image.mp hy
    · intro y hy z hz h
      obtain ⟨v,rfl⟩ := (Finset.mem_filter.mp hy).2
      obtain ⟨w,rfl⟩ := (Finset.mem_filter.mp hz).2
      exact hSep v w h
  let all := S.biUnion near
  have hAll : all.card ≤ S.card * 4^(PaletteWord.generators A L T).card := by
    calc
      _ ≤ ∑ s ∈ S, (near s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ S, 4^(PaletteWord.generators A L T).card :=
        Finset.sum_le_sum fun s _ => hnear s
      _ = _ := by simp
  apply (Finset.card_le_card (t := all.image q) ?_).trans (Finset.card_image_le.trans hAll)
  intro t ht
  obtain ⟨hne,hcol⟩ := Finset.mem_erase.mp ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hcol
  let g := (enumeration A L S R u i).val
  by_cases h : moveRel (A : Set G) x (g • x)
  · have he : edge A L S R u i x = x := by
      change (if moveRel (A : Set G) x (g • x) then x else g • x) = x
      rw [if_pos h]
    exact (hne (congrArg (q ∘ c) he)).elim
  · have he : edge A L S R u i x = g • x := by
      change (if moveRel (A : Set G) x (g • x) then x else g • x) = g • x
      rw [if_neg h]
    rw [he]
    have hg : g ∈ moves A L S R u := (enumeration A L S R u i).property
    obtain ⟨a,b,s,ha,hb,hs,heq⟩ := (moves_mem A L S).mp hg
    have hRT : R ≤ T := (Nat.le_add_right _ _).trans (hT s hs)
    have hb' := ambient_generators_mono A L hRT hb
    have ha' := ambient_conj A L s (hT s hs) ha
    obtain ⟨d,hd,hdEq⟩ := hc (g • x)
    have hm : 2*u+u+u = 4*u := by omega
    have hmove : d*b*(s*a*s⁻¹) ∈ ambient A L T (4*u) := by
      rw [←hm]
      exact ambient_mul A L (ambient_mul A L hd hb') ha'
    refine Finset.mem_image.mpr ⟨c (g • x),Finset.mem_biUnion.mpr ⟨s,hs,?_⟩,rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨d*b*(s*a*s⁻¹),hmove,?_⟩,⟨_,rfl⟩⟩
    rw [←hdEq,←heq]
    simp [mul_smul,mul_assoc]

/-- One center pullback and one finite palette reduction. -/
theorem colors_step {R T u p : ℕ} (hT : ∀ s ∈ S, R + 2 * L.len s ≤ T) :
    HasColor (X := X) A L S T (4*u) p →
    HasColor (X := X) A L S R u (paletteBound (S.card * 4^(PaletteWord.generators A L T).card) p) := by
  rintro ⟨q,hqm,hq⟩
  obtain ⟨c,hcm,hc,hSep⟩ := exists_measurable_move_centers (X := X) (ambient A L T (2*u))
    (ambient_one A L _ _) (fun _ => ambient_inv A L)
  let B := S.card * 4^(PaletteWord.generators A L T).card
  let k := reduceDistinct B (edge A L S R u) (q ∘ c)
  have hProp : Proper (edge A L S R u) (q ∘ c) :=
    centers_proper A L S hT hc hq
  have hCard := centers_card A L S hT hc hSep q
  exact ⟨k,reduceDistinct_measurable B _ (edge_measurable A L S R u) (hqm.comp hcm),
    (proper_iff A L S _ _ _ k).mp (reduceDistinct_proper B _ hProp hCard)⟩

end MetabelianHyperfinite.PaletteStep
