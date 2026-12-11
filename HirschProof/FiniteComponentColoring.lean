import HirschProof.NearGeometry
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.List.OfFn

set_option autoImplicit false

namespace LocalHirschHyperfinite
open Set MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- The ordinary counterpart of the Borel finite cover definition. -/
def OrdinaryAsdimLE (D : BorelNear X) (d : ℕ) (A : Set X) : Prop :=
  ∀ r : ℕ, ∃ U : Fin (d+1) → Set X, ∃ R : ℕ,
    (∀ i, U i ⊆ A) ∧ (∀ x ∈ A, ∃ i, x ∈ U i) ∧ ∀ i, D.boundComp (U i) r R

namespace BorelNear
variable (D : BorelNear X)

section Parametric
variable {P : Type*} [MeasurableSpace P] [MeasurableEq P]

/-- Add an inert standard Borel parameter to a countably charted metric. -/
def parameterNear (P : Type*) [MeasurableSpace P] [MeasurableEq P] : BorelNear (P×X) where
  near := fun r u v => u.1 = v.1 ∧ D.near r u.2 v.2
  refl := fun r x => ⟨rfl,D.refl r x.2⟩
  symm := by
    intro r x y h
    exact ⟨h.1.symm,D.symm r h.2⟩
  mono := by
    intro r s hrs x y h
    exact ⟨h.1,D.mono hrs h.2⟩
  triangle := by
    intro r s x y z h k
    exact ⟨h.1.trans k.1,D.triangle h.2 k.2⟩
  zero := fun h => Prod.ext h.1 (D.zero h.2)
  borel := fun r =>
    (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).inter
      ((D.borel r).preimage (measurable_fst.snd.prodMk measurable_snd.snd))
  moves := fun n x => (x.1,D.moves n x.2)
  measurable_moves := fun n => measurable_fst.prodMk ((D.measurable_moves n).comp measurable_snd)
  moves_cover := by
    intro r x y h
    obtain ⟨n,hn⟩ := D.moves_cover h.2
    exact ⟨n,Prod.ext h.1 hn⟩
  uniformly_finite := by
    classical
    intro r
    obtain ⟨N,hN⟩ := D.uniformly_finite r
    refine ⟨N,fun p => ?_⟩
    obtain ⟨t,ht,hp⟩ := hN p.2
    refine ⟨t.image (fun x => (p.1,x)),Finset.card_image_le.trans ht,?_⟩
    intro q hq
    exact Finset.mem_image.mpr ⟨q.2,hp _ hq.2,Prod.ext hq.1 rfl⟩

theorem comp_parameter_iff {A : Set (P×X)} (p : P) (r : ℕ) (x y : X) :
    (D.parameterNear P).comp r A (p,x) (p,y) ↔ D.comp r {z | (p,z) ∈ A} x y := by
  constructor
  · intro h
    have hx : (p,x) ∈ A := h.1
    refine ⟨hx,?_⟩
    have H {v : P×X} (hh : Relation.ReflTransGen ((D.parameterNear P).edge r A) (p,x) v) :
        v.1 = p ∧ Relation.ReflTransGen (D.edge r {z | (p,z) ∈ A}) x v.2 := by
      induction hh with
      | refl => exact ⟨rfl,.refl⟩
      | @tail a b hab he ih =>
        have hb : b.1 = p := he.2.2.1.symm.trans ih.1
        refine ⟨hb,ih.2.tail ⟨?_,?_,he.2.2.2⟩⟩
        · have ha : (p,a.2)=a := Prod.ext ih.1.symm rfl
          change (p,a.2)∈A
          rw [ha]; exact he.1
        · have hb' : (p,b.2)=b := Prod.ext hb.symm rfl
          change (p,b.2)∈A
          rw [hb']; exact he.2.1
    exact (H h.2).2
  · intro h
    exact D.comp_map (fun z => (p,z)) (fun _ hz => hz)
      (by intro u v _ _ h; exact ⟨rfl,h⟩) h

end Parametric

section Selection
variable [StandardBorelSpace X]

private def bestIndex (A : Set X) (r : ℕ) (f : X → ℝ) (x : X) (i : ℕ) : Prop :=
  (x ∉ A ∧ i = 0) ∨
    (D.comp r A x (D.moves i x) ∧
      ∀ j : ℕ, D.comp r A x (D.moves j x) → f (D.moves i x) ≤ f (D.moves j x))

private theorem measurableSet_bestIndex {A : Set X} (hA : MeasurableSet A)
    (r : ℕ) {f : X → ℝ} (hf : Measurable f) (i : ℕ) :
    MeasurableSet {x | D.bestIndex A r f x i} := by
  have hC (j : ℕ) : MeasurableSet {x | D.comp r A x (D.moves j x)} :=
    (D.measurableSet_comp hA r).preimage (measurable_id.prodMk (D.measurable_moves j))
  have hL : MeasurableSet {x | x ∉ A ∧ i=0} := by
    by_cases h : i = 0
    · simp only [h,and_true]
      exact hA.compl
    · simp [h]
  apply hL.union
  apply (hC i).inter
  change MeasurableSet {x | ∀ j : ℕ,
    D.comp r A x (D.moves j x) → f (D.moves i x) ≤ f (D.moves j x)}
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro j
  convert (hC j).compl.union
    (measurableSet_le (hf.comp (D.measurable_moves i)) (hf.comp (D.measurable_moves j))) using 1
  ext x
  simp [imp_iff_not_or,Function.comp_def]

private theorem exists_bestIndex {A : Set X} {r R : ℕ}
    (hR : D.boundComp A r R) (f : X → ℝ) (x : X) :
    ∃ i, D.bestIndex A r f x i := by
  classical
  by_cases hx : x∈A
  · let C := {y | D.comp r A x y}
    have hC : C.Finite := (D.ball_finite R x).subset (fun _ h => hR h)
    have hnon : C.Nonempty := ⟨x,D.comp_refl hx⟩
    obtain ⟨v,hv,hmin⟩ := Set.exists_min_image C f hC hnon
    obtain ⟨i,hi⟩ := D.moves_cover (hR hv)
    refine ⟨i,Or.inr ⟨?_,?_⟩⟩
    · rw [hi]; exact hv
    · intro j hj
      rw [hi]
      exact hmin _ hj
  · exact ⟨0,Or.inl ⟨hx,rfl⟩⟩

/-- Borel choice of a common representative of each bounded component. -/
theorem exists_measurable_component_representative {A : Set X} {r R : ℕ}
    (hA : MeasurableSet A) (hR : D.boundComp A r R) :
    ∃ p : X → X, Measurable p ∧
      (∀ x ∈ A, D.comp r A x (p x)) ∧
      ∀ ⦃x y⦄, D.comp r A x y → p x = p y := by
  classical
  obtain ⟨f,hf⟩ := exists_measurableEmbedding_real X
  let w (x : X) := Nat.find (D.exists_bestIndex hR f x)
  let p (x : X) := D.moves (w x) x
  have hp (x : X) (hx : x∈A) : D.comp r A x (p x) ∧
      ∀ j, D.comp r A x (D.moves j x) → f (p x) ≤ f (D.moves j x) := by
    exact (Nat.find_spec (D.exists_bestIndex hR f x)).resolve_left (fun h => h.1 hx)
  have hmin {x y : X} (h : D.comp r A x y) : f (p x) ≤ f y := by
    obtain ⟨j,hj⟩ := D.moves_cover (hR h)
    rw [← hj] at h ⊢
    exact (hp x h.1).2 j h
  refine ⟨p,?_,fun x hx => (hp x hx).1,?_⟩
  · exact Measurable.find D.measurable_moves
      (fun i => D.measurableSet_bestIndex hA r hf.measurable i)
      (D.exists_bestIndex hR f)
  · intro x y h
    have hxp := (hp x (D.comp_start h)).1
    have hyp := (hp y (D.comp_end h)).1
    apply hf.injective
    exact le_antisymm (hmin (D.comp_trans h hyp))
      (hmin (D.comp_trans (D.comp_symm h) hxp))

end Selection

section Coding
variable [StandardBorelSpace X]

private def indexHit (p : X×X) (n : ℕ) : Prop :=
  D.moves n p.1 = p.2 ∨ ((∀ j, D.moves j p.1 ≠ p.2) ∧ n=0)

private theorem exists_indexHit (p : X×X) : ∃ n, D.indexHit p n := by
  by_cases h : ∃ n, D.moves n p.1 = p.2
  · obtain ⟨n,hn⟩ := h
    exact ⟨n,Or.inl hn⟩
  · exact ⟨0,Or.inr ⟨fun j hj => h ⟨j,hj⟩,rfl⟩⟩

private theorem measurableSet_indexHit (n : ℕ) :
    MeasurableSet {p : X×X | D.indexHit p n} := by
  have hm (i : ℕ) : MeasurableSet {p : X×X | D.moves i p.1 = p.2} :=
    measurableSet_eq_fun ((D.measurable_moves i).comp measurable_fst) measurable_snd
  apply (hm n).union
  change MeasurableSet {p : X×X | (∀ j, D.moves j p.1 ≠ p.2) ∧ n=0}
  by_cases h : n = 0
  · have he : {p : X×X | (∀ j, D.moves j p.1 ≠ p.2) ∧ n=0} =
        ⋂ j : ℕ, {p : X×X | D.moves j p.1 = p.2}ᶜ := by
      ext p
      simp [h]
    rw [he]
    exact MeasurableSet.iInter fun j => (hm j).compl
  · simp [h]

private noncomputable def indexOf (p : X×X) : ℕ :=
  @Nat.find (D.indexHit p) (Classical.decPred _) (D.exists_indexHit p)

private theorem measurable_indexOf : Measurable D.indexOf := by
  classical
  exact measurable_find D.exists_indexHit D.measurableSet_indexHit

private theorem moves_indexOf {p : X×X} (h : ∃ j, D.moves j p.1 = p.2) :
    D.moves (D.indexOf p) p.1 = p.2 := by
  classical
  exact (Nat.find_spec (D.exists_indexHit p)).resolve_right (fun q =>
    let ⟨j,hj⟩ := h; q.1 j hj)

private noncomputable def useCode {d : ℕ} (L : List (Fin (d+1))) (p : X×X) :
    Fin (d+1) := L[D.indexOf p]?.getD 0

private theorem measurable_useCode {d : ℕ} (L : List (Fin (d+1))) :
    Measurable (D.useCode L) :=
  (measurable_of_countable (fun n : ℕ => L[n]?.getD 0)).comp D.measurable_indexOf

private def codedRegion {d : ℕ} (W : Set X) (s : ℕ)
    (L : List (Fin (d+1))) (i : Fin (d+1)) : Set (X×X) :=
  {p | D.comp s W p.1 p.2 ∧ D.useCode L p = i}

private theorem measurableSet_codedRegion {d : ℕ} {W : Set X} (hW : MeasurableSet W)
    (s : ℕ) (L : List (Fin (d+1))) (i : Fin (d+1)) :
    MeasurableSet (D.codedRegion W s L i) :=
  (D.measurableSet_comp hW s).inter ((D.measurable_useCode L) (measurableSet_singleton i))

private def validCode {d : ℕ} (W : Set X) (s r R : ℕ)
    (L : List (Fin (d+1))) (p : X) : Prop :=
  ∀ (i : Fin (d+1)) (a b : ℕ),
    (D.parameterNear X).comp r (D.codedRegion W s L i) (p,D.moves a p) (p,D.moves b p) →
    D.near R (D.moves a p) (D.moves b p)

private theorem measurableSet_validCode {d : ℕ} {W : Set X} (hW : MeasurableSet W)
    (s r R : ℕ) (L : List (Fin (d+1))) : MeasurableSet {p | D.validCode W s r R L p} := by
  change MeasurableSet {p | ∀ (i : Fin (d+1)) (a b : ℕ),
    (D.parameterNear X).comp r (D.codedRegion W s L i) (p,D.moves a p) (p,D.moves b p) →
    D.near R (D.moves a p) (D.moves b p)}
  simp only [Set.setOf_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  have hA : MeasurableSet {p | (D.parameterNear X).comp r (D.codedRegion W s L i)
      (p,D.moves a p) (p,D.moves b p)} :=
    ((D.parameterNear X).measurableSet_comp (D.measurableSet_codedRegion hW s L i) r).preimage
      ((measurable_id.prodMk (D.measurable_moves a)).prodMk (measurable_id.prodMk (D.measurable_moves b)))
  have hB : MeasurableSet {p | D.near R (D.moves a p) (D.moves b p)} :=
    (D.borel R).preimage ((D.measurable_moves a).prodMk (D.measurable_moves b))
  convert hA.compl.union hB using 1
  ext p
  simp [imp_iff_not_or]

private theorem exists_validCode {d s r R HW : ℕ} {A W : Set X}
    (hW : W ⊆ A) (hWc : D.boundComp W s HW)
    (V : Fin (d+1) → Set X) (hVcov : ∀ x ∈ A, ∃ i, x ∈ V i)
    (hVb : ∀ i, D.boundComp (V i) r R) (p : X) :
    ∃ L : List (Fin (d+1)), D.validCode W s r R L p := by
  classical
  let C := {x | D.comp s W p x}
  have hC : C.Finite := (D.ball_finite HW p).subset (fun x hx => hWc hx)
  let B := hC.toFinset.sup (fun x => D.indexOf (p,x))
  let f (x : X) : Fin (d+1) := if hx : x ∈ A then Classical.choose (hVcov x hx) else 0
  have hf {x : X} (hx : x ∈ A) : x ∈ V (f x) := by
    simp only [f,dif_pos hx]
    exact Classical.choose_spec (hVcov x hx)
  let L := List.ofFn (fun i : Fin (B+1) => f (D.moves i.val p))
  have hL {x : X} (hx : x ∈ C) : D.useCode L (p,x) = f x := by
    have hle : D.indexOf (p,x) ≤ B := Finset.le_sup (f := fun x => D.indexOf (p,x))
      (hC.mem_toFinset.mpr hx)
    have hlt : D.indexOf (p,x) < L.length := by simpa only [L,List.length_ofFn] using Nat.lt_succ_of_le hle
    have hmove : D.moves (D.indexOf (p,x)) p = x :=
      D.moves_indexOf (D.moves_cover (hWc hx))
    simp only [useCode,List.getElem?_eq_getElem hlt,Option.getD_some,L,List.getElem_ofFn,hmove]
  refine ⟨L,?_⟩
  intro i a b h
  have hsub : {z | (p,z) ∈ D.codedRegion W s L i} ⊆ V i := by
    rintro x ⟨hx,hix⟩
    rw [hL hx] at hix
    exact hix ▸ hf (hW (D.comp_end hx))
  exact hVb i (D.comp_mono hsub le_rfl ((D.comp_parameter_iff p r _ _).mp h))

/-- A finite-component measurable piece admits the ordinary radius/range
cover bounds with measurable color sets. This realizes Lemma 4.3 by coding
the finite color assignments using the countable possible displacements. -/
theorem borel_cover_on_bounded_components {d r R s B : ℕ} {A W : Set X}
    (hW : W ⊆ A) (hWm : MeasurableSet W) (hWr : D.boundComp W s B) (hrs : r ≤ s)
    (V : Fin (d+1) → Set X) (hVcov : ∀ x ∈ A, ∃ i, x ∈ V i)
    (hVb : ∀ i, D.boundComp (V i) r R) :
    ∃ U : Fin (d+1) → Set X, (∀ i, U i ⊆ W) ∧ (∀ i, MeasurableSet (U i)) ∧
      (∀ x ∈ W, ∃ i, x ∈ U i) ∧ ∀ i, D.boundComp (U i) r R := by
  classical
  obtain ⟨p,hp,hpx,hpe⟩ := D.exists_measurable_component_representative hWm hWr
  obtain ⟨e,he⟩ := exists_surjective_nat (List (Fin (d+1)))
  have hEx (x : X×X) : ∃ n, D.validCode W s r R (e n) x.1 := by
    obtain ⟨L,hL⟩ := D.exists_validCode hW hWr V hVcov hVb x.1
    obtain ⟨n,rfl⟩ := he L
    exact ⟨n,hL⟩
  let idx (x : X×X) := Nat.find (hEx x)
  let c (x : X×X) := D.useCode (e (idx x)) x
  have hcm : Measurable c := Measurable.find (fun n => D.measurable_useCode (e n))
    (fun n => (D.measurableSet_validCode hWm s r R (e n)).preimage measurable_fst) hEx
  have idx_const (q u v : X) : idx (q,u) = idx (q,v) := by
    rfl
  let W' (i : Fin (d+1)) := {x∈W | c (p x,x) = i}
  refine ⟨W',fun _ _ hx => hx.1,fun i => ?_,fun x hx => ⟨c (p x,x),hx,rfl⟩,?_⟩
  · exact hWm.inter ((hcm.comp (hp.prodMk measurable_id)) (measurableSet_singleton i))
  · intro i x y hxy
    have hx : x∈W := (D.comp_start hxy).1
    have hy : y∈W := (D.comp_end hxy).1
    let q := p x
    let T := e (idx (q,x))
    have hq {z : X} (hz : D.comp r (W' i) x z) : p z = q :=
      (hpe (D.comp_mono (fun _ h => h.1) hrs hz)).symm
    have hW' {u : X} (hu : u∈W' i) (hh : p u = q) :
        u ∈ {z | (q,z) ∈ D.codedRegion W s T i} := by
      refine ⟨D.comp_symm (hh ▸ hpx u hu.1),?_⟩
      have hc : c (q,u)=i := hh ▸ hu.2
      simpa only [c,T,idx_const q u x] using hc
    have hpath : D.comp r {z | (q,z) ∈ D.codedRegion W s T i} x y := by
      have hxi : x ∈ W' i := hxy.1
      refine ⟨hW' hxi rfl,?_⟩
      have h := hxy.2
      clear hxy hy
      induction h with
      | refl => exact .refl
      | tail hpath hstep ih =>
        exact ih.tail ⟨hW' hstep.1 (hq ⟨hxi,hpath⟩),
          hW' hstep.2.1 (hq ⟨hxi,hpath.tail hstep⟩),hstep.2.2⟩
    have hvalid : D.validCode W s r R T q := Nat.find_spec (hEx (q,x))
    obtain ⟨a,ha⟩ := D.moves_cover (hWr (D.comp_symm (hpx x hx)))
    obtain ⟨b,hb⟩ := D.moves_cover (hWr (D.comp_symm
      (hq hxy ▸ hpx y hy)))
    change D.moves a q = x at ha
    change D.moves b q = y at hb
    rw [← ha,← hb] at hpath ⊢
    exact hvalid i a b ((D.comp_parameter_iff q r _ _).2 hpath)

end Coding
end BorelNear
end LocalHirschHyperfinite
