import MetabelianProof.CutNear
import Mathlib.Combinatorics.SimpleGraph.Paths

set_option autoImplicit false

namespace LocalHirschHyperfinite.BorelNear
open Set
variable {X : Type*} [MeasurableSpace X] (D : BorelNear X)

theorem mixed_bound_of_thicken {A U : Set X} {r a b : ℕ}
    (hAU : A ⊆ D.thicken U a) (h : D.boundComp U (a+r+a) b) :
    D.boundComp A (r) (a+b+a) := by
  classical
  let f : X → X := fun x => if hx : x ∈ A then Classical.choose (hAU hx) else x
  have hf {x : X} (hx : x ∈ A) : f x ∈ U ∧ D.near a x (f x) := by
    simp only [f,dif_pos hx]
    exact Classical.choose_spec (hAU hx)
  intro x y hxy
  have hx := hf (D.comp_start hxy)
  have hy := hf (D.comp_end hxy)
  have hc : D.comp (a+r+a) U (f x) (f y) := by
    apply D.comp_map f (fun _ hz => (hf hz).1) _ hxy
    intro u v hu hv huv
    exact D.triangle (D.triangle (D.symm a (hf hu).2) huv) (hf hv).2
  exact D.triangle (D.triangle hx.2 (h hc)) (D.symm a hy.2)

theorem boundComp_thicken {U : Set X} {r a b : ℕ}
    (h : D.boundComp U (a+r+a) b) : D.boundComp (D.thicken U a) r (a+b+a) :=
  D.mixed_bound_of_thicken Subset.rfl h

theorem asdim_thicken {U : Set X} {b a : ℕ} (h : BorelAsdimLE D b U) :
    BorelAsdimLE D b (D.thicken U a) := by
  intro r
  obtain ⟨V,R,hV,hVm,hcov,hB⟩ := h (a+r+a)
  refine ⟨fun i => D.thicken (V i) a,a+R+a,
    fun i => D.thicken_mono_set (hV i) a,
    fun i => D.measurableSet_thicken (hVm i) a,?_,fun i => D.boundComp_thicken (hB i)⟩
  rintro x ⟨y,hy,hxy⟩
  obtain ⟨i,hi⟩ := hcov y hy
  exact ⟨i,y,hi,hxy⟩

theorem asdim_restrict {U A : Set X} {b : ℕ} (hU : BorelAsdimLE D b U)
    (hA : MeasurableSet A) (hAU : A ⊆ U) : BorelAsdimLE D b A := by
  intro r
  obtain ⟨V,R,hV,hVm,hcov,hB⟩ := hU r
  refine ⟨fun i => V i ∩ A,R, fun _ => inter_subset_right,
    fun i => (hVm i).inter hA,?_,fun i => D.boundComp_mono inter_subset_left le_rfl le_rfl (hB i)⟩
  intro x hx
  obtain ⟨i,hi⟩ := hcov x (hAU hx)
  exact ⟨i,hi,hx⟩

theorem comp_mono_near (D' : BorelNear X) {A : Set X} {r s : ℕ}
    (ht : ∀ ⦃x y⦄, x ∈ A → y ∈ A → D.near r x y → D'.near s x y)
    {x y : X} (h : D.comp r A x y) : D'.comp s A x y := by
  exact D.comp_map id (fun _ ha => ha) ht h

private def subgraph (r : ℕ) (t : Finset X) : SimpleGraph (↑t : Type _) where
  Adj x y := D.near r x.val y.val ∧ x ≠ y
  symm := ⟨fun _ _ h => ⟨D.symm r h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private theorem walk_near {r : ℕ} {t : Finset X} {u v : (↑t : Type _)}
    (p : (D.subgraph r t).Walk u v) : D.near (r*p.length) u.val v.val := by
  induction p with
  | nil => exact D.refl _ _
  | cons hu p ih =>
    simpa [SimpleGraph.Walk.length_cons,Nat.mul_add,Nat.add_comm] using D.triangle hu.1 ih

theorem near_mul_card_of_comp {r : ℕ} {A : Set X} {x y : X}
    (h : D.comp r A x y) (t : Finset X) (ht : ∀ z, D.comp r A x z → z ∈ t) :
    D.near (r*t.card) x y := by
  classical
  have hx := h.1
  have hxt := ht x (D.comp_refl hx)
  let u : (↑t : Type _) := ⟨x,hxt⟩
  have hw {z : X} (hz : Relation.ReflTransGen (D.edge r A) x z) :
      Nonempty ((D.subgraph r t).Walk u ⟨z,ht z ⟨hx,hz⟩⟩) := by
    induction hz with
    | refl => exact ⟨.nil⟩
    | @tail b c hb hbc ih =>
      by_cases he : b = c
      · subst c; exact ih
      · obtain ⟨p⟩ := ih
        exact ⟨p.concat ⟨hbc.2.2,fun hbc' => he (congrArg Subtype.val hbc')⟩⟩
  obtain ⟨p⟩ := hw h.2
  have hlen : p.bypass.length ≤ t.card := by
    have hlt := p.bypass_isPath.length_lt
    simpa using hlt.le
  exact D.mono (Nat.mul_le_mul_left r hlen) (D.walk_near p.bypass)

/-- A uniform cardinality bound on the components converts to a diameter bound. -/
theorem boundComp_of_small {A : Set X} {r N : ℕ}
    (h : ∀ x, ∃ t : Finset X, t.card ≤ N ∧ ∀ y, D.comp r A x y → y ∈ t) :
    D.boundComp A r (r*N) := by
  intro x y hxy
  obtain ⟨t,ht,hxt⟩ := h x
  exact D.mono (Nat.mul_le_mul_left r ht) (D.near_mul_card_of_comp hxy t hxt)

theorem boundComp_of_comparison (D' : BorelNear X) {A : Set X} {r s R : ℕ}
    (hstep : ∀ ⦃x y⦄, x ∈ A → y ∈ A → D.near r x y → D'.near s x y)
    (h : D'.boundComp A s R) : ∃ L, D.boundComp A r L := by
  obtain ⟨N,hN⟩ := D'.uniformly_finite R
  refine ⟨r*N,D.boundComp_of_small (fun x => ?_)⟩
  obtain ⟨t,ht,hxt⟩ := hN x
  exact ⟨t,ht,fun _ hxy => hxt _ (h (D.comp_mono_near D' hstep hxy))⟩

end LocalHirschHyperfinite.BorelNear
