import MetabelianProof.CutAddWalls
import MetabelianProof.CutChartBounds
import MetabelianProof.CutCross

set_option autoImplicit false

namespace MetabelianHyperfinite.Cut

open Set PaletteWord LocalHirschHyperfinite
open scoped IsMulCommutative

variable {G X : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X]
  {D H : Subgroup G} [IsMulCommutative H] [IsMulCommutative D]
  {Bd : Finset D} {Bh : Finset H}
  {hBd : ∀ ⦃g⦄, g ∈ Bd → g⁻¹ ∈ Bd} {hBh : ∀ ⦃g⦄, g ∈ Bh → g⁻¹ ∈ Bh}

/-- The constants for a color step depend on the previous diameter bound and
the coordinate estimates. They can be evaluated before choosing the radius. -/
def stepSide (a B : ℕ) (forward : ℕ → ℕ) :=
  2 * forward (B + 2 * a) + forward (B + 2 * a + 1) + 1

def stepInverse (a B : ℕ) (forward inverse : ℕ → ℕ) :=
  inverse (stepSide a B forward + 2 * forward (B + 2 * a))

def stepDiameter (a B s : ℕ) (forward inverse : ℕ → ℕ) :=
  max B (s * (stepInverse a B forward inverse + (B + 2 * a)) + 2 * (a + B))

def stepRadius (a B s : ℕ) (forward inverse : ℕ → ℕ) :=
  let R := B + 2 * a
  let C := stepInverse a B forward inverse
  max (R + 1) (max (C + a) (2 * (s * (C + R) + R)))

theorem process_color
    {S : Finset G} {Y Z : Set X} {A : Set G} {N T a B : ℕ}
    (F : State (wordNear (X := X) Bd hBd) a Y S A (Fin (abelianRank D) → Fin 2) B)
    (hS1 : 1 ∈ S) (hSinv : ∀ g ∈ S, g⁻¹ ∈ S)
    (hY : MeasurableSet Y) (hZ : MeasurableSet Z) (hHA : (H : Set G) ⊆ A)
    (e : S → D →* H) (good : S → S → Prop)
    (hWord : ∀ j g, g ∈ Bd → e j g ∈ Bh)
    (hConj : ∀ (j : S) (g : D), ((e j g : H) : G) = j.val * g.val * j.val⁻¹)
    (hRepair : ∀ i j, good i j → ∀ x ∈ Y, ∃ b : H, IsWord Bh 1 b ∧
      b • x = ((j.val : G) * (i.val : G)⁻¹) • x)
    (hSep : ∀ z ∈ Z, ∀ z' ∈ Z, (wordNear (X := X) Bh hBh).near (6 * N) z z' → z = z')
    (hCrossSep : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ i j, ¬good i j →
      ∀ u v : H, IsWord Bh (3 * N) u → IsWord Bh (3 * N) v →
      ((v : G) * (j.val * i.val⁻¹) * (u : G)) • z ≠ z')
    (φ : X → H →* Multiplicative (Fin (abelianRank D) → ℤ))
    (forward inverse : ℕ → ℕ)
    (hφ : ∀ u, Measurable (fun z => (φ z u).toAdd))
    (hFor : ∀ z u r, IsWord Bh r u → ∀ i, |(φ z u).toAdd i| ≤ (forward r : ℤ))
    (hGood : ∀ z ∈ Z, GoodChart Bh N (φ z) z)
    (hInv : ∀ z j (m : ℕ) x, (visibleStabilizer Bh T z).comap (e j) ≤ MulAction.stabilizer D x →
      ∀ g : D, (∀ i, |(φ z (e j g)).toAdd i| ≤ (m : ℤ)) →
        (wordNear (X := X) Bd hBd).near (inverse m) x (g • x))
    (hN : stepRadius a B S.card forward inverse ≤ N) :
    ∃ F' : State (wordNear (X := X) Bd hBd) a Y S A (Fin (abelianRank D) → Fin 2)
        (stepDiameter a B S.card forward inverse),
      (∀ j, (F.families j).support ⊆ (F'.families j).support) ∧
      F'.Protects (⋃ z ∈ Z, (wordNear (X := X) Bh hBh).ball z N)
        (stepInverse a B forward inverse) := by
  classical
  let P := wordNear (X := X) Bh hBh
  let W := wordNear (X := X) Bd hBd
  let idS : S := ⟨1, hS1⟩
  let R := B + 2 * a
  let p := stepSide a B forward
  let C := stepInverse a B forward inverse
  have hR : R + 1 ≤ N := (le_max_left _ _).trans hN
  have hC : C + a ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hC' : 2 * (S.card * (C + R) + R) ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  let coord := localCoord Bh N Z φ
  have hComm (j : S) (g : D) (x : X) : e j g • (j.val • x) = j.val • (g • x) := by
    change ((e j g : H) : G) • (j.val • x) = j.val • (g.val • x)
    rw [hConj, ← mul_smul, inv_mul_cancel_right, mul_smul]
  have hId (g : D) (x : X) : e idS g • x = g • x := by
    have h := hComm idS g x
    simpa only [idS, one_smul] using h
  have hDP {r : ℕ} {x y : X} (hxy : W.near r x y) : P.near r x y := by
    obtain ⟨g, hg, rfl⟩ := (wordNear_near_iff (hInv := hBd)).mp hxy
    exact (wordNear_near_iff (hInv := hBh)).mpr ⟨e idS g, word_map (e idS) (hWord idS) hg, hId _ _⟩
  have hStab (j : S) {z x : X} (hx : j.val • x ∈ P.ball z (4 * N)) :
      (visibleStabilizer Bh T z).comap (e j) ≤ MulAction.stabilizer D x := by
    obtain ⟨u, _, hu⟩ := (wordNear_near_iff (hInv := hBh)).mp hx
    intro g hg
    have he : e j g • z = z := visibleStabilizer_le_stabilizer Bh T z hg
    have he' : e j g • (j.val • x) = j.val • x := by rw [← hu, ← mul_smul, mul_comm, mul_smul, he]
    rw [hComm] at he'
    change g • x = x
    simpa only [smul_left_cancel_iff] using he'
  let L := (ball Bh (4 * N)).image (fun g : H => (g : G))
  have hL (g : G) (hg : g ∈ L) : g ∈ A := by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hg
    exact hHA u.property
  have hCenter {z x : X} (hx : P.near (2 * N) z x) : moveRel (univ : Set G) x z := by
    obtain ⟨u, _, rfl⟩ := (wordNear_near_iff (hInv := hBh)).mp hx
    exact ⟨(u.val)⁻¹, mem_univ _, inv_smul_smul u.val z⟩
  have hLMove {x y : X} (h : P.near (4 * N) x y) : moveRel (L : Set G) x y := by
    obtain ⟨u, hu, he⟩ := h
    exact ⟨u.val, Finset.mem_image_of_mem _ hu, he⟩
  have hMove {z x y : X} (hz : z ∈ Z) (hx : x ∈ P.ball z (4 * N)) (hy : y ∈ P.ball z (4 * N))
      (hxy : W.near R x y) : Close (forward R) (coord z x) (coord z y) :=
    localCoord_close hz (hGood z hz) (by omega) (fun u hu => hFor z u R hu) hx hy (hDP hxy)
  have hCross {i j : S} {x y z z' : X} (hz : z ∈ Z) (hz' : z' ∈ Z)
      (hx : i.val • x ∈ P.ball z (2 * N)) (hy : j.val • y ∈ P.ball z' (2 * N))
      (hxY : i.val • x ∈ Y) (_ : j.val • y ∈ Y) (hxy : W.near R x y) :
      z = z' ∧ Close (forward (R + 1)) (coord z (i.val • x)) (coord z' (j.val • y)) :=
    cross_estimate (fun s : S => s.val) e good hWord hConj hRepair hSep hCrossSep hGood
      (fun z _ u hu => hFor z u (R + 1) hu) hR hz hz' hx hy hxY hxy
  have hLocal {j : S} {x y z : X} (hz : z ∈ Z)
      (hx : j.val • x ∈ P.ball z (2 * N)) (hy : j.val • y ∈ P.ball z (2 * N))
      (hClose : Close (p + 2 * forward R) (coord z (j.val • x)) (coord z (j.val • y)))
      (hxy : W.near N x y) : W.near C x y := by
    have hx' : j.val • x ∈ P.ball z (4 * N) := P.mono (by omega) hx
    obtain ⟨g, _, rfl, hDiff⟩ := localCoord_conjugate_move (act := (j.val • ·))
      (hWord j) (hComm j) hz (hGood z hz) (by omega) hx' (P.mono (by omega) hy) hxy
    apply hInv z j _ x (hStab j hx') g
    intro i
    rw [← congrFun hDiff i]
    exact (close_symm hClose) i
  have hInternal {z x y : X} (hz : z ∈ Z) (hxy : W.comp a (P.ball z (2 * N)) x y)
      (hClose : Close (p + 2 * forward R) (coord z x) (coord z y)) : W.near C x y := by
    have hxy' : W.comp a (P.ball z (4 * N)) x y :=
      W.comp_mono (fun _ h => P.mono (by omega) h) le_rfl hxy
    have hx : idS.val • x ∈ P.ball z (4 * N) := by
      simpa only [idS, one_smul] using W.comp_start hxy'
    obtain ⟨g, rfl, hDiff⟩ := localCoord_comp (hWord idS) hId hz (hGood z hz) (by omega) hxy'
    apply hInv z idS _ x (hStab idS hx) g
    intro i
    rw [← congrFun hDiff i]
    exact (close_symm hClose) i
  have hMargin : 2 * forward R + forward (R + 1) < p := by
    change 2 * forward R + forward (R + 1) < 2 * forward R + forward (R + 1) + 1
    omega
  exact add_walls F hS1 hSinv hY hZ (measurable_localCoord hBh hZ hGood hφ)
    hL (fun _ _ => hCenter) (fun _ _ => hLMove) hC' hC hMargin (fun _ _ => hDP)
    (fun _ _ _ => hMove) (fun _ _ _ _ _ _ => hCross) (fun _ _ _ _ => hLocal) (fun _ _ _ => hInternal)

end MetabelianHyperfinite.Cut
