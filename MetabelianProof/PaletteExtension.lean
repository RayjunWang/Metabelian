import MetabelianProof.PaletteGraph

set_option autoImplicit false

namespace LocalHirschHyperfinite.FiniteNeighborColoring

variable {X : Type*} {d p : ℕ}

/-- A coloring is proper on a domain when it separates every edge inside that domain. -/
def ProperOn (edge : Fin d → X → X) (D : Set X) (q : X → Fin p) : Prop :=
  ∀ i x, x ∈ D → edge i x ∈ D → edge i x ≠ x → q x ≠ q (edge i x)

private theorem exists_fresh (hp : d + 1 ≤ p) (f : Fin d → Fin p) :
    ∃ c : Fin p, ∀ i, c ≠ f i := by
  classical
  by_contra! h
  have hsub : (Finset.univ : Finset (Fin p)) ⊆ Finset.univ.image f := by
    intro c _
    obtain ⟨i, hi⟩ := h c
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

private theorem extend_one (edge : Fin d → X → X) (hs : Symmetric edge)
    (hp : d + 1 ≤ p) (D : Set X) (q : X → Fin p) (hq : ProperOn edge D q)
    (z : X) : ∃ q' : X → Fin p, ProperOn edge (insert z D) q' ∧
      ∀ x ∈ D, q' x = q x := by
  classical
  by_cases hz : z ∈ D
  · exact ⟨q, by simpa only [Set.insert_eq_of_mem hz] using hq, fun _ _ => rfl⟩
  obtain ⟨c, hc⟩ := exists_fresh hp (fun i => q (edge i z))
  let q' := Function.update q z c
  have hz' : q' z = c := Function.update_self _ _ _
  have hne (x : X) (hx : x ≠ z) : q' x = q x := Function.update_of_ne hx _ _
  refine ⟨q', ?_, fun x hx => hne x (fun h => hz (h ▸ hx))⟩
  intro i x hx hix hi
  by_cases hxz : x = z
  · subst x
    rw [hz', hne _ hi]
    exact hc i
  by_cases hixz : edge i x = z
  · obtain ⟨j, hj⟩ := hs i x hi
    rw [hixz] at hj
    rw [hixz, hz', hne _ hxz]
    exact ((hc j : c ≠ q (edge j z)).trans_eq (congrArg q hj)).symm
  · rw [hne _ hxz, hne _ hixz]
    exact hq i x ((Set.mem_insert_iff.mp hx).resolve_left hxz)
      ((Set.mem_insert_iff.mp hix).resolve_left hixz) hi

/-- Extend a proper partial coloring of a countable graph using one more color
than the maximum number of neighbors. -/
theorem extend_properOn [Countable X] [Nonempty X]
    (edge : Fin d → X → X) (hs : Symmetric edge) (hp : d + 1 ≤ p)
    (D : Set X) (q : X → Fin p) (hq : ProperOn edge D q) :
    ∃ q' : X → Fin p, Proper edge q' ∧ ∀ x ∈ D, q' x = q x := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat X
  let Stage := {s : Set X × (X → Fin p) // ProperOn edge s.1 s.2}
  let s₀ : Stage := ⟨(D, q), hq⟩
  let step (n : ℕ) (s : Stage) := extend_one edge hs hp s.val.1 s.val.2 s.prop (e n)
  let next (n : ℕ) (s : Stage) : Stage :=
    ⟨(insert (e n) s.val.1, (step n s).choose), (step n s).choose_spec.1⟩
  let S : ℕ → Stage := Nat.rec s₀ next
  have hDomain (n : ℕ) : (S (n+1)).val.1 = insert (e n) (S n).val.1 := rfl
  have hStable (n : ℕ) (v : X) (hv : v ∈ (S n).val.1) :
      (S (n+1)).val.2 v = (S n).val.2 v := (step n (S n)).choose_spec.2 v hv
  have hDom : Monotone (fun n => (S n).val.1) :=
    monotone_nat_of_le_succ fun n => by
      change (S n).val.1 ⊆ (S (n+1)).val.1
      rw [hDomain]
      exact Set.subset_insert _ _
  have hEq (n m : ℕ) (hnm : n ≤ m) (v : X) (hv : v ∈ (S n).val.1) :
      (S m).val.2 v = (S n).val.2 v :=
    Nat.le_induction rfl (fun r hnr ih => (hStable r v (hDom hnr hv)).trans ih) m hnm
  have occurs (v : X) : ∃ n, v ∈ (S n).val.1 := by
    obtain ⟨n, rfl⟩ := he v
    exact ⟨n+1, by rw [hDomain]; exact Set.mem_insert _ _⟩
  let q' (v : X) := (S (occurs v).choose).val.2 v
  have hq' (n : ℕ) (v : X) (hv : v ∈ (S n).val.1) : q' v = (S n).val.2 v := by
    let m := max n (occurs v).choose
    exact (hEq _ m (le_max_right _ _) v (occurs v).choose_spec).symm.trans
      (hEq n m (le_max_left _ _) v hv)
  refine ⟨q', ?_, fun v hv => hq' 0 v hv⟩
  intro i v hi
  let m := max (occurs v).choose (occurs (edge i v)).choose
  have hv : v ∈ (S m).val.1 := hDom (le_max_left _ _) (occurs v).choose_spec
  have hiv : edge i v ∈ (S m).val.1 := hDom (le_max_right _ _) (occurs (edge i v)).choose_spec
  rw [hq' m v hv, hq' m (edge i v) hiv]
  exact (S m).prop i v hv hiv hi

end LocalHirschHyperfinite.FiniteNeighborColoring
