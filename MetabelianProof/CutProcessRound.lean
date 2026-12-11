import MetabelianProof.CutProcessColor
import MetabelianProof.CutCenters

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord LocalHirschHyperfinite
open scoped IsMulCommutative

variable {G X : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X]
  {D H : Subgroup G} [IsMulCommutative H] [IsMulCommutative D] [Group.FG D] [Group.FG H]
  {Bd : Finset D} {Bh : Finset H}
  {hBd : ∀ ⦃g⦄, g ∈ Bd → g⁻¹ ∈ Bd} {hBh : ∀ ⦃g⦄, g ∈ Bh → g⁻¹ ∈ Bh}

def centerDomain (H : Subgroup G) (Y : Set X) : Set X :=
  RelImage (moveRel (H : Set G)) Y

theorem process_round
    {S : Finset G} {Y : Set X} {A : Set G} {T a B m : ℕ}
    {hBh : ∀ ⦃g⦄, g ∈ Bh → g⁻¹ ∈ Bh}
    (F : State (wordNear (X := X) Bd hBd) a Y S A (Fin (abelianRank D) → Fin 2) B)
    (hGen : Subgroup.closure (Bd : Set D) = ⊤)
    (hS1 : 1 ∈ S) (hSinv : ∀ g ∈ S, g⁻¹ ∈ S)
    (hY : MeasurableSet Y) (hHA : (H : Set G) ⊆ A)
    (e : S → D →* H) (good : S → S → Prop)
    (hWord : ∀ j g, g ∈ Bd → e j g ∈ Bh)
    (hConj : ∀ (j : S) (g : D), ((e j g : H) : G) = j.val * g.val * j.val⁻¹)
    (hRepair : ∀ i j, good i j → ∀ x ∈ Y, ∃ b : H, IsWord Bh 1 b ∧
      b • x = (j.val * i.val⁻¹) • x)
    (hCrossPalette : ∀ N : ℕ, 0 < N →
      ∃ q : X → Fin m, Measurable q ∧
        ∀ z ∈ centerDomain H Y, ∀ i j, ¬good i j →
          ∀ u v : H, IsWord Bh (3 * N) u → IsWord Bh (3 * N) v →
            q z ≠ q (((v : G) * (j.val * i.val⁻¹) * (u : G)) • z)) :
    ∃ N B' C : ℕ, ∃ F' : State (wordNear (X := X) Bd hBd) a Y S A (Fin (abelianRank D) → Fin 2) B',
      T < N ∧ (∀ j, (F.families j).support ⊆ (F'.families j).support) ∧
      F'.Protects {x | x ∈ Y ∧ WithinIsolator Bh T (10 * N) x} C := by
  classical
  let P := wordNear (X := X) Bh hBh
  let W := wordNear (X := X) Bd hBd
  obtain ⟨φ, E, Q, hφ, hFor, hGood, hInv⟩ :=
    exists_uniform_chart_bounds (X := X) Bd hBd hGen Bh T e
  let Bn : ℕ → ℕ := fun k => Nat.rec B (fun _ b => stepDiameter a b S.card E Q) k
  let m' := centerPaletteSize Bh * m
  let rad (j : Fin m') := stepRadius a (Bn j.val) S.card E Q
  let inv (j : Fin m') := stepInverse a (Bn j.val) E Q
  let N := max (T + 1) (Finset.univ.sup rad)
  let C := Finset.univ.sup inv
  have hT : T < N := (Nat.lt_succ_self T).trans_le (le_max_left _ _)
  have hN (j : Fin m') : rad j ≤ N :=
    (Finset.le_sup (f := rad) (Finset.mem_univ j)).trans (le_max_right _ _)
  have hC (j : Fin m') : inv j ≤ C := Finset.le_sup (f := inv) (Finset.mem_univ j)
  obtain ⟨Z, q, hZ, hq, hCover, hSep⟩ :=
    exists_scheduled_centers (X := X) Bh hBh N
  obtain ⟨q', hq', hCross⟩ := hCrossPalette N ((Nat.zero_le T).trans_lt hT)
  let colors : (Fin (centerPaletteSize Bh) × Fin m) ≃ Fin m' :=
    Fintype.equivFinOfCardEq (by simp [m'])
  let color (z : X) := colors (q z, q' z)
  have hColor : Measurable color :=
    (measurable_of_countable colors).comp (hq.prodMk hq')
  let Z' (i : Fin m') : Set X := Z ∩ (centerDomain H Y ∩
    ({x | WithinIsolator Bh T (10 * N) x} ∩ {z | color z = i}))
  have hDomain : MeasurableSet (centerDomain H Y) :=
    measurableSet_relImage (moveRel_measurable (H : Set G)) (fun x y h =>
      (orbitRel_iff_move x y).mpr (moveRel_subset (Set.subset_univ (H : Set G)) x y h)) hY
  have hZ' (i : Fin m') : MeasurableSet (Z' i) := hZ.inter (hDomain.inter
    ((measurableSet_withinIsolator Bh T _).inter (measurableSet_eq_fun hColor measurable_const)))
  let CoverUpTo (k : ℕ) : Set X := ⋃ (i : Fin m') (_ : i.val < k), ⋃ z ∈ Z' i, P.ball z N
  have hStep (k : ℕ) (hk : k ≤ m') :
      ∃ Fk : State W a Y S A (Fin (abelianRank D) → Fin 2) (Bn k),
        (∀ j, (F.families j).support ⊆ (Fk.families j).support) ∧ Fk.Protects (CoverUpTo k) C := by
    induction k with
    | zero =>
      refine ⟨F, fun _ => subset_rfl, ?_⟩
      intro x y hx _
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨hn, _⟩ := mem_iUnion.mp hi
      exact (Nat.not_lt_zero i.val hn).elim
    | succ k ih =>
      obtain ⟨Fk, hFk, hPk⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin m' := ⟨k, Nat.lt_of_succ_le hk⟩
      have hChoice {z z' : X} (hz : z ∈ Z' i) (hz' : z' ∈ Z' i) :
          q z = q z' ∧ q' z = q' z' := by
        have he := colors.injective (hz.2.2.2.trans hz'.2.2.2.symm)
        exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
      have hSep' (z : X) (hz : z ∈ Z' i) (z' : X) (hz' : z' ∈ Z' i)
          (hNear : P.near (6 * N) z z') : z = z' :=
        hSep z hz.1 z' hz'.1 (hChoice hz hz').1 hNear
      have hCross' (z : X) (hz : z ∈ Z' i) (z' : X) (hz' : z' ∈ Z' i)
          (s t : S) (hBad : ¬ good s t) (u v : H) (hu : IsWord Bh (3 * N) u) (hv : IsWord Bh (3 * N) v) :
          ((v : G) * (t.val * s.val⁻¹) * (u : G)) • z ≠ z' := by
        intro he
        exact hCross z hz.2.1 s t hBad u v hu hv (he ▸ (hChoice hz hz').2)
      obtain ⟨Fnext, hMore, hNext⟩ := process_color Fk hS1 hSinv hY (hZ' i) hHA e good
        hWord hConj hRepair hSep' hCross' φ E Q hφ hFor (fun z hz => hGood z N hz.2.2.1) hInv (hN i)
      refine ⟨Fnext, (fun j => (hFk j).trans (hMore j)), ?_⟩
      have hold := State.protects_mono le_rfl subset_rfl hMore hPk
      intro x y hx hxy
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨hjk, hxj⟩ := mem_iUnion.mp hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hjk) with hlt | he
      · exact hold (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hlt, hxj⟩⟩) hxy
      · have hji : j = i := Fin.ext he
        subst j
        exact W.mono (hC i) (hNext hxj hxy)
  obtain ⟨F', hIncludes, hProtected⟩ := hStep m' le_rfl
  refine ⟨N, Bn m', C, F', hT, hIncludes, ?_⟩
  intro x y hx hxy
  obtain ⟨z, hz, hClose⟩ := hCover x
  obtain ⟨u, _, hu⟩ := (wordNear_near_iff (hInv := hBh)).mp hClose
  have hxZ : z ∈ Z' (color z) :=
    ⟨hz, ⟨x, hx.1, u.val, u.property, hu⟩, hu ▸ (withinIsolator_smul Bh T _ u x).mpr hx.2, rfl⟩
  exact hProtected (mem_iUnion.mpr ⟨color z, mem_iUnion.mpr ⟨(color z).isLt,
    mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hxZ, P.symm _ hClose⟩⟩⟩⟩) hxy

end MetabelianHyperfinite.Cut
