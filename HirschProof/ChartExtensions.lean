import HirschProof.ChartModel

set_option autoImplicit false

open Set

namespace LocalHirschHyperfinite.ChartModel

variable {Γ : Type*} [Group Γ] [Countable Γ]
variable (cap : Layer Γ → ℕ) (j : Layer Γ)

def ProperOn (D : Finset Γ) (c : Γ → Palette cap j) : Prop :=
  ∀ a ∈ j.val, ∀ v ∈ D, a*v ∈ D → c (a*v) ≠ c v

private noncomputable def neighbors (v : Γ) : Finset Γ := by
  classical
  exact (j.val.image (fun t => t*v)) ∪ (j.val.image (fun t => t⁻¹*v))

private theorem neighbors_card (v : Γ) : (neighbors j v).card ≤ 2 * j.val.card := by
  classical
  unfold neighbors
  have h := Finset.card_union_le (j.val.image (fun t => t*v))
    (j.val.image (fun t => t⁻¹*v))
  exact h.trans ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (by omega))

private theorem exists_fresh (c : Γ → Palette cap j) (v : Γ) :
    ∃ i : Palette cap j, ∀ t ∈ neighbors j v, i ≠ c t := by
  classical
  by_contra! h
  have hs : (Finset.univ : Finset (Palette cap j)) ⊆ (neighbors j v).image c := by
    intro i _
    obtain ⟨t,ht,rfl⟩ := h i
    exact Finset.mem_image.mpr ⟨t,ht,rfl⟩
  have hc := ((Finset.card_le_card hs).trans Finset.card_image_le).trans (neighbors_card j v)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  omega

private theorem extend_one (D : Finset Γ) (c : Γ → Palette cap j) (hc : ProperOn cap j D c)
    (x : Γ) :
    ∃ d : Γ → Palette cap j, ProperOn cap j (by classical exact insert x D) d ∧
      ∀ v ∈ D, d v = c v := by
  classical
  by_cases hx : x ∈ D
  · exact ⟨c, by simpa [hx] using hc, fun _ _ => rfl⟩
  obtain ⟨q,hq⟩ := exists_fresh cap j c x
  let d := Function.update c x q
  have hother (v : Γ) (hv : v ≠ x) : d v = c v := Function.update_of_ne hv q c
  have hat : d x = q := Function.update_self _ _ _
  refine ⟨d, ?_, fun v hv => hother v (fun h => hx (h ▸ hv))⟩
  intro a ha v hv hav
  have ha1 : a ≠ 1 := fun h => j.prop (h ▸ ha)
  by_cases hvx : v = x
  · subst v
    have hne : a*x ≠ x := by simpa using ha1
    rw [hat, hother (a*x) hne, ne_comm]
    exact hq _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
  · by_cases hax : a*v = x
    · rw [hax, hat, hother _ hvx]
      have hv' : a⁻¹*x = v := by rw [← hax, inv_mul_cancel_left]
      exact hq _ (hv' ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
    · rw [hother _ hax, hother _ hvx]
      exact hc a ha v ((Finset.mem_insert.mp hv).resolve_left hvx)
        ((Finset.mem_insert.mp hav).resolve_left hax)

/-- A finite proper pattern extends to the entire Cayley graph of the layer. -/
theorem extend_layer (D : Finset Γ) (c : Γ → Palette cap j) (hc : ProperOn cap j D c) :
    ∃ q : Γ → Palette cap j, (∀ u ∈ j.val, ∀ v, q (u*v) ≠ q v) ∧ ∀ v ∈ D, q v = c v := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat Γ
  let Stage := {s : Finset Γ × (Γ → Palette cap j) // ProperOn cap j s.1 s.2}
  let s₀ : Stage := ⟨(D,c),hc⟩
  let step (n : ℕ) (s : Stage) := extend_one cap j s.val.1 s.val.2 s.prop (e n)
  let next (n : ℕ) (s : Stage) : Stage :=
    ⟨(insert (e n) s.val.1,(step n s).choose),(step n s).choose_spec.1⟩
  let S : ℕ → Stage := Nat.rec s₀ next
  have hDomain (n : ℕ) : (S (n+1)).val.1 = insert (e n) (S n).val.1 := rfl
  have hStable (n : ℕ) (v : Γ) (hv : v ∈ (S n).val.1) :
      (S (n+1)).val.2 v = (S n).val.2 v := (step n (S n)).choose_spec.2 v hv
  have hDom : Monotone (fun n => (S n).val.1) :=
    monotone_nat_of_le_succ fun n => by
      change (S n).val.1 ⊆ (S (n+1)).val.1
      rw [hDomain]
      exact Finset.subset_insert _ _
  have hEq (n m : ℕ) (hnm : n ≤ m) (v : Γ) (hv : v ∈ (S n).val.1) :
      (S m).val.2 v = (S n).val.2 v := by
    refine Nat.le_induction rfl (fun r hnr ih => ?_) m hnm
    exact (hStable r v (hDom hnr hv)).trans ih
  have occurs (v : Γ) : ∃ n, v ∈ (S n).val.1 := by
    obtain ⟨n,rfl⟩ := he v
    exact ⟨n+1,by rw [hDomain]; exact Finset.mem_insert_self _ _⟩
  let q (v : Γ) := (S (occurs v).choose).val.2 v
  have hq (n : ℕ) (v : Γ) (hv : v ∈ (S n).val.1) : q v = (S n).val.2 v := by
    let m := max n (occurs v).choose
    exact (hEq _ m (le_max_right _ _) v (occurs v).choose_spec).symm.trans
      (hEq n m (le_max_left _ _) v hv)
  refine ⟨q,?_,fun v hv => hq 0 v hv⟩
  intro u hu v
  let m := max (occurs v).choose (occurs (u*v)).choose
  have hv : v ∈ (S m).val.1 := hDom (le_max_left _ _) (occurs v).choose_spec
  have huv : u*v ∈ (S m).val.1 := hDom (le_max_right _ _) (occurs (u*v)).choose_spec
  rw [hq m v hv, hq m (u*v) huv]
  exact (S m).prop u hu v hv huv

/-- The complete compact chart realizes any finite family of valid partial layer patterns. -/
theorem extend_patterns (D : Layer Γ → Finset Γ) (c : Patterns cap)
    (hc : ∀ j, ProperOn cap j (D j) (fun v => c (j,v))) :
    ∃ z : Space cap, ∀ j v, v ∈ D j → z.val (j,v) = c (j,v) := by
  classical
  have hext (i : Layer Γ) := extend_layer cap i (D i) (fun v => c (i,v)) (hc i)
  choose q hq hEq using hext
  let z : Space cap := ⟨fun a => q a.1 a.2, fun j u hu v => hq j u hu v⟩
  exact ⟨z,hEq⟩

end LocalHirschHyperfinite.ChartModel
