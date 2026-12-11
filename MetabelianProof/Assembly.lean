import MetabelianProof.CoreRelations
import Definitions.Def_HellmanLevy_CBER_IsHyperfinite

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set

variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
variable [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]

private def tail (E : ℕ → CellFamily G X) (n : ℕ) (x y : X) : Prop :=
  ∀ k : {k : ℕ // n ≤ k}, (E k.val).rel x y

private theorem tail_borel (E : ℕ → CellFamily G X) (n : ℕ) : BorelRel (tail E n) :=
  BorelRel.iInter (fun k : {k : ℕ // n ≤ k} => (E k.val).measurable_rel)

private theorem tail_mono {E : ℕ → CellFamily G X} {n m : ℕ} {x y : X}
    (hnm : n ≤ m) (h : tail E n x y) : tail E m x y :=
  fun k => h ⟨k.val,hnm.trans k.property⟩

/-- Combine the two pointwise exhaustions using the first return to the
support of the primary rows. The bounded enumeration prefix makes each
pulled-back class finite. -/
theorem hyperfinite_of_two_exhaustions (U : Set X) (hU : MeasurableSet U)
    (E F : ℕ → CellFamily G X) (_hE : ∀ n, (E n).support = U)
    (_hF : ∀ n, (F n).support = univ)
    (hEevent : ∀ ⦃x y⦄, x ∈ U → y ∈ U → (MulAction.orbitRel G X).r x y →
      ∃ N, ∀ n ≥ N, (E n).rel x y)
    (hFevent : ∀ ⦃x y⦄, x ∉ U → y ∉ U → (MulAction.orbitRel G X).r x y →
      ∃ N, ∀ n ≥ N, (F n).rel x y) :
    HellmanLevy.CBER.IsHyperfinite (MulAction.orbitRel G X).r := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let P (i : ℕ) : Set X := {x | e i • x ∈ U ∧ ∀ j < i, e j • x ∉ U}
  let Z : Set X := ⋃ i, P i
  have hFirst {i j : ℕ} {x : X} (hi : x ∈ P i) (hj : x ∈ P j) : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (hj.2 i h hi.1).elim
    · exact h
    · exact (hi.2 j h hj.1).elim
  have hP (i : ℕ) : MeasurableSet (P i) := by
    have heq : P i = (fun x : X => e i • x) ⁻¹' U ∩ ⋂ j : Fin i, (fun x : X => e j.val • x) ⁻¹' Uᶜ := by
      ext x
      simp only [P, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_compl_iff]
      exact and_congr_right (fun _ => ⟨fun h j => h j j.isLt, fun h j hj => h ⟨j,hj⟩⟩)
    rw [heq]
    exact (hU.preimage (measurable_const_smul _)).inter
      (MeasurableSet.iInter fun j => hU.compl.preimage (measurable_const_smul (e j.val)))
  have hZ : MeasurableSet Z := MeasurableSet.iUnion hP
  have hHit {x : X} : x ∈ Z ↔ ∃ g : G, g • x ∈ U := by
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨e i,hi.1⟩
    · rintro ⟨g,hg⟩
      obtain ⟨i,rfl⟩ := he g
      have h : ∃ n, e n • x ∈ U := ⟨i,hg⟩
      exact mem_iUnion.mpr ⟨Nat.find h,Nat.find_spec h,fun j hj => Nat.find_min h hj⟩
  have hUZ : U ⊆ Z := fun x hx => hHit.mpr ⟨1, by simpa only [one_smul] using hx⟩
  have hZMove {x y : X} (hxy : (MulAction.orbitRel G X).r x y) (hx : x ∈ Z) : y ∈ Z := by
    obtain ⟨a,ha⟩ := hHit.mp hx
    obtain ⟨g,hg⟩ := hxy
    exact hHit.mpr ⟨a*g,by simpa only [mul_smul,hg] using ha⟩
  let inZ (n : ℕ) (x y : X) : Prop :=
    ∃ i j : Fin (n+1), x ∈ P i.val ∧ y ∈ P j.val ∧ tail E n (e i.val • x) (e j.val • y)
  let outside (n : ℕ) (x y : X) : Prop := x ∉ Z ∧ y ∉ Z ∧ tail F n x y
  let R (n : ℕ) (x y : X) : Prop := x = y ∨ inZ n x y ∨ outside n x y
  have hInZ {n : ℕ} {x y : X} (h : inZ n x y) : x ∈ Z ∧ y ∈ Z := by
    obtain ⟨i,j,hi,hj,_⟩ := h
    exact ⟨mem_iUnion.mpr ⟨i.val,hi⟩,mem_iUnion.mpr ⟨j.val,hj⟩⟩
  have hWithin {n : ℕ} {x y : X} (h : inZ n x y) : (MulAction.orbitRel G X).r x y := by
    obtain ⟨i,j,_,_,ht⟩ := h
    obtain ⟨g,hg⟩ := (E n).withinOrbit _ _ (ht ⟨n,le_rfl⟩)
    refine ⟨(e i.val)⁻¹ * (g * e j.val),?_⟩
    simp only [mul_smul,hg,inv_smul_smul]
  refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | h | h)
      · exact Or.inl h.symm
      · obtain ⟨i,j,hi,hj,ht⟩ := h
        exact Or.inr (Or.inl ⟨j,i,hj,hi,fun k => (E k.val).symm (ht k)⟩)
      · exact Or.inr (Or.inr ⟨h.2.1,h.1,fun k => (F k.val).symm (h.2.2 k)⟩)
    · rintro x y z (rfl | hxy | hxy) h' <;> try exact h'
      · rcases h' with rfl | hyz | hyz
        · exact Or.inr (Or.inl hxy)
        · obtain ⟨i,j,hi,hj,ht⟩ := hxy
          obtain ⟨l,k,hl,hk,ht'⟩ := hyz
          obtain rfl : j = l := Fin.ext (hFirst hj hl)
          exact Or.inr (Or.inl ⟨i,k,hi,hk,fun m => (E m.val).trans (ht m) (ht' m)⟩)
        · exact (hyz.1 (hInZ hxy).2).elim
      · rcases h' with rfl | hyz | hyz
        · exact Or.inr (Or.inr hxy)
        · exact (hxy.2.1 (hInZ hyz).1).elim
        · exact Or.inr (Or.inr ⟨hxy.1,hyz.2.1,fun k => (F k.val).trans (hxy.2.2 k) (hyz.2.2 k)⟩)
  · intro n
    apply BorelRel.or (R := Eq) (measurableSet_eq_fun measurable_fst measurable_snd)
    apply BorelRel.or
    · apply BorelRel.iUnion
      intro i
      apply BorelRel.iUnion
      intro j
      exact ((hP (i : Fin (n+1)).val).preimage measurable_fst).inter
        (((hP (j : Fin (n+1)).val).preimage measurable_snd).inter
          ((tail_borel E n).preimage (((measurable_const_smul (e i.val)).comp measurable_fst).prodMk
            ((measurable_const_smul (e j.val)).comp measurable_snd))))
    · exact (tail_borel F n).restrict hZ.compl
  · intro n x
    let FiniteClass (i j : Fin (n+1)) : Set X :=
      (fun y => e j.val • y) ⁻¹' {z | (E n).rel (e i.val • x) z}
    have hClass (i j : Fin (n+1)) : (FiniteClass i j).Finite := by
      apply ((E n).finite_class _).preimage
      intro a _ b _ hab
      have h := congrArg (fun z : X => (e j.val)⁻¹ • z) hab
      simpa only [inv_smul_smul] using h
    have hClasses : (⋃ i, ⋃ j, FiniteClass i j).Finite :=
      finite_iUnion fun i => finite_iUnion (hClass i)
    apply (((finite_singleton x).union hClasses).union ((F n).finite_class x)).subset
    rintro y (rfl | h | h)
    · exact Or.inl (Or.inl (mem_singleton _))
    · obtain ⟨i,j,_,_,ht⟩ := h
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,ht ⟨n,le_rfl⟩⟩⟩))
    · exact Or.inr (h.2.2 ⟨n,le_rfl⟩)
  · intro n x y h
    rcases h with h | ⟨i,j,hi,hj,ht⟩ | ⟨hx,hy,ht⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i.castSucc,j.castSucc,hi,hj,tail_mono (Nat.le_succ n) ht⟩)
    · exact Or.inr (Or.inr ⟨hx,hy,tail_mono (Nat.le_succ n) ht⟩)
  · intro x y
    constructor
    · intro hxy
      by_cases hx : x ∈ Z
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp (hZMove hxy hx)
        have hh : (MulAction.orbitRel G X).r (e i • x) (e j • y) := by
          obtain ⟨g,hg⟩ := hxy
          refine ⟨e i * g * (e j)⁻¹,?_⟩
          simp only [mul_smul,inv_smul_smul,hg]
        obtain ⟨N,hN⟩ := hEevent hi.1 hj.1 hh
        let n := max (max i j) N
        exact ⟨n,Or.inr (Or.inl
          ⟨⟨i,(le_max_left i j |>.trans (le_max_left _ N)).trans_lt (Nat.lt_succ_self n)⟩,
           ⟨j,(le_max_right i j |>.trans (le_max_left _ N)).trans_lt (Nat.lt_succ_self n)⟩,
           hi,hj,fun k => hN k.val ((le_max_right _ N).trans k.property)⟩)⟩
      · have hy : y ∉ Z := fun hy => hx (hZMove ((MulAction.orbitRel G X).iseqv.symm hxy) hy)
        obtain ⟨N,hN⟩ := hFevent (fun h => hx (hUZ h)) (fun h => hy (hUZ h)) hxy
        exact ⟨N,Or.inr (Or.inr ⟨hx,hy,fun k => hN k.val k.property⟩)⟩
    · rintro ⟨n,rfl | h | h⟩
      · exact (MulAction.orbitRel G X).iseqv.refl x
      · exact hWithin h
      · exact (F n).withinOrbit _ _ (h.2.2 ⟨n,le_rfl⟩)

end MetabelianHyperfinite
