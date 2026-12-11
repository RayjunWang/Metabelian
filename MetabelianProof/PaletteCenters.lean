import MetabelianProof.PaletteGraph
import MetabelianProof.PaletteWords
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
noncomputable section

namespace LocalHirschHyperfinite.FiniteNeighborColoring

variable {X : Type*} {d : ℕ}

private def close (edge : Fin d → X → X) (S : Set X) : Set X :=
  S ∪ ⋃ i, edge i ⁻¹' S

private theorem inClose (edge : Fin d → X → X) (S : Set X) (x : X) :
    x ∈ close edge S ↔ x ∈ S ∨ ∃ i, edge i x ∈ S := by
  simp [close]

private theorem close_measurable [MeasurableSpace X] {edge : Fin d → X → X}
    (he : ∀ i, Measurable (edge i)) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet (close edge S) :=
  hS.union (MeasurableSet.iUnion fun i => he i hS)

private theorem close_mono (edge : Fin d → X → X) {S U : Set X} (h : S ⊆ U) :
    close edge S ⊆ close edge U := by
  intro x hx
  rw [inClose] at hx ⊢
  exact hx.imp (fun hx => h hx) (fun ⟨i,hi⟩ => ⟨i,h hi⟩)

private def Independent (edge : Fin d → X → X) (S : Set X) : Prop :=
  ∀ (i : Fin d) (x : X), x ∈ S → edge i x ∈ S → edge i x = x

private def centers (edge : Fin d → X → X) : List (Set X) → Set X
  | [] => ∅
  | U :: L => centers edge L ∪ (U \ close edge (centers edge L))

private theorem centers_spec [MeasurableSpace X] {edge : Fin d → X → X}
    (he : ∀ i, Measurable (edge i)) (hs : Symmetric edge) (L : List (Set X))
    (hL : ∀ U ∈ L, MeasurableSet U ∧ Independent edge U) :
    MeasurableSet (centers edge L) ∧ Independent edge (centers edge L) ∧
      ∀ U ∈ L, U ⊆ close edge (centers edge L) := by
  induction L with
  | nil => exact ⟨MeasurableSet.empty,fun _ _ h => h.elim,by simp⟩
  | cons U L ih =>
    obtain ⟨hm,hI,hcov⟩ := ih (fun V hV => hL V (List.mem_cons_of_mem U hV))
    obtain ⟨hUm,hUI⟩ := hL U List.mem_cons_self
    let S := centers edge L
    let T := U \ close edge S
    change MeasurableSet (S ∪ T) ∧ Independent edge (S ∪ T) ∧
      ∀ V ∈ U :: L, V ⊆ close edge (S ∪ T)
    refine ⟨hm.union (hUm.diff (close_measurable he hm)),?_,?_⟩
    · intro i x hx hy
      rcases hx with hx|hx <;> rcases hy with hy|hy
      · exact hI i x hx hy
      · by_contra hn
        obtain ⟨j,hj⟩ := hs i x hn
        exact hy.2 ((inClose edge S _).2 (Or.inr ⟨j,hj.symm ▸ hx⟩))
      · exact (hx.2 ((inClose edge S _).2 (Or.inr ⟨i,hy⟩))).elim
      · exact hUI i x hx.1 hy.1
    · intro V hV x hx
      rcases List.mem_cons.mp hV with rfl|hV
      · by_cases h : x ∈ close edge S
        · exact close_mono edge Set.subset_union_left h
        · exact (inClose edge _ _).2 (Or.inl (Or.inr ⟨hx,h⟩))
      · exact close_mono edge Set.subset_union_left (hcov _ hV hx)

/-- Choose a Borel center at each vertex, either the vertex itself or one of
its listed neighbors. Distinct centers are never neighbors. -/
theorem exists_measurable_center_map [MeasurableSpace X] [StandardBorelSpace X]
    (edge : Fin d → X → X) (he : ∀ i, Measurable (edge i)) (hs : Symmetric edge) :
    ∃ c : X → X, Measurable c ∧
      (∀ x, c x = x ∨ ∃ i, edge i x = c x) ∧
      ∀ x y i, edge i (c x) = c y → c x = c y := by
  classical
  obtain ⟨q,hq,hPr⟩ := exists_borel_greedy_coloring edge he hs
  let U (i : Fin (d+1)) : Set X := {x | q x = i}
  let L := List.ofFn U
  let S := centers edge L
  have hUs (V : Set X) (hV : V ∈ L) : MeasurableSet V ∧ Independent edge V := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hV
    refine ⟨hq (measurableSet_singleton _),fun j x hx hy => ?_⟩
    by_contra hn
    exact hPr j x hn (hx.trans hy.symm)
  obtain ⟨hSm,hSI,hcov⟩ := centers_spec he hs L hUs
  let defaultMoves (k : ℕ) (x : X) := if hk : k < d then edge ⟨k,hk⟩ x else x
  have hMeas (k : ℕ) : Measurable (defaultMoves k) := by
    by_cases hk : k < d
    · simpa [defaultMoves,hk] using he ⟨k,hk⟩
    · rw [show defaultMoves k = (id : X → X) from funext (fun _ => dif_neg hk)]
      exact measurable_id
  have hex (x : X) : ∃ k, defaultMoves k x ∈ S := by
    have h : x ∈ close edge S := hcov (U (q x)) (List.mem_ofFn.mpr ⟨q x,rfl⟩) rfl
    rcases (inClose edge S x).mp h with h|⟨i,h⟩
    · exact ⟨d,by simpa [defaultMoves] using h⟩
    · exact ⟨i.val,by simpa [defaultMoves,i.isLt] using h⟩
  let c (x : X) := defaultMoves (Nat.find (hex x)) x
  refine ⟨c,Measurable.find hMeas (fun k => hMeas k hSm) hex,?_,?_⟩
  · intro x
    by_cases hlt : Nat.find (hex x) < d
    · exact Or.inr ⟨⟨_,hlt⟩,by simp only [c,defaultMoves,dif_pos hlt]⟩
    · exact Or.inl (by simp only [c,defaultMoves,dif_neg hlt])
  · intro x y i heq
    have hx : c x ∈ S := Nat.find_spec (hex x)
    have hy : c y ∈ S := Nat.find_spec (hex y)
    exact (hSI i _ hx (heq ▸ hy)).symm.trans heq

end LocalHirschHyperfinite.FiniteNeighborColoring

namespace MetabelianHyperfinite

open LocalHirschHyperfinite.FiniteNeighborColoring

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- For a finite symmetric set of moves, choose a Borel separated net even if
the action has stabilizers. A move fixing its input imposes no constraint. -/
theorem exists_measurable_move_centers (B : Finset G) (h1 : 1 ∈ B)
    (hInv : ∀ g ∈ B, g⁻¹ ∈ B) :
    ∃ c : X → X, Measurable c ∧
      (∀ x, moveRel (B : Set G) x (c x)) ∧
      ∀ (x y : X), moveRel (B : Set G) (c x) (c y) → c x = c y := by
  classical
  let e : Fin B.card ≃ B := Fintype.equivFinOfCardEq (Fintype.card_coe B) |>.symm
  let edge (i : Fin B.card) (x : X) := (e i).val • x
  have hInvEdge : Symmetric edge := by
    intro i x _
    let g : G := (e i).val
    let j := e.symm ⟨g⁻¹,hInv g (e i).property⟩
    exact ⟨j,by change (e j).val • (g • x) = x; rw [e.apply_symm_apply]; exact inv_smul_smul _ _⟩
  obtain ⟨c,hc,hMove,hSep⟩ := exists_measurable_center_map edge
    (fun i => measurable_const_smul (e i).val) hInvEdge
  refine ⟨c,hc,?_,?_⟩
  · intro x
    rcases hMove x with hx|⟨i,hi⟩
    · exact ⟨1,h1,(one_smul G x).trans hx.symm⟩
    · exact ⟨(e i).val,(e i).property,hi⟩
  · rintro x y ⟨g,hg,heq⟩
    let i := e.symm ⟨g,hg⟩
    apply hSep x y i
    change (e i).val • c x = c y
    rwa [e.apply_symm_apply]

end MetabelianHyperfinite
