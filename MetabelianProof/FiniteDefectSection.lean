import MetabelianProof.PaletteBox
import Mathlib.GroupTheory.FiniteAbelian.Basic

set_option autoImplicit false
noncomputable section

namespace MetabelianHyperfinite

open scoped BigOperators
open PaletteWord

private theorem lift_free_hom {I B Q : Type*} [Fintype I] [CommGroup B] [CommGroup Q]
    (f : B →* Q) (hf : Function.Surjective f)
    (k : Multiplicative (I → ℤ) →* Q) :
    ∃ l : Multiplicative (I → ℤ) →* B, ∀ x, f (l x) = k x := by
  classical
  let b (i : I) : Multiplicative (I → ℤ) := Multiplicative.ofAdd (Pi.single i 1)
  choose a ha using fun i : I => hf (k (b i))
  let l : Multiplicative (I → ℤ) →* B :=
    { toFun := fun z => PaletteBox.eval a (Multiplicative.toAdd z)
      map_one' := PaletteBox.eval_zero a
      map_mul' := fun _ _ => PaletteBox.eval_add _ _ _ }
  refine ⟨l,fun z => ?_⟩
  have hrepr : (∏ i : I, b i ^ (Multiplicative.toAdd z) i) = z := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    change (∑ i, (Multiplicative.toAdd z) i • Pi.single i (1 : ℤ)) = Multiplicative.toAdd z
    simp only [← Pi.single_smul', zsmul_eq_mul, mul_one, Finset.univ_sum_single]
    rfl
  change f (∏ i : I, a i ^ (Multiplicative.toAdd z) i) = k z
  simp only [map_prod,map_zpow,ha]
  conv_rhs => rw [← hrepr, map_prod]; simp only [map_zpow]

/-- A section with linearly bounded word lifts and finitely many defects after
projection through the abelian group. -/
structure FiniteDefectSection {H B Q : Type*} [Group H] [CommGroup B] [Group Q]
    (ρ : H →* B) (f : B →* Q) (T : Finset Q) where
  lift : Q → H
  lift_one : lift 1 = 1
  projects : ∀ v, f (ρ (lift v)) = v
  letters : Finset H
  words : ∀ R v, IsWord T R v → IsWord letters (R+1) (lift v)
  defects : Finset B
  defect_mem : ∀ u v, ρ (lift (u*v)) * (ρ (lift v))⁻¹ * (ρ (lift u))⁻¹ ∈ defects

theorem exists_finiteDefectSection {H B Q : Type*} [Group H] [CommGroup B]
    [CommGroup Q] [Group.FG Q] (ρ : H →* B) (hρ : Function.Surjective ρ)
    (f : B →* Q) (hf : Function.Surjective f) (T : Finset Q) :
    Nonempty (FiniteDefectSection ρ f T) := by
  classical
  obtain ⟨ι,J,fι,fJ,p,hp,e,⟨E⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod Q
  let F := Multiplicative (J → ℤ)
  let D := (i : ι) → Multiplicative (ZMod (p i ^ e i))
  letI (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  letI : Finite D := inferInstanceAs (Finite ((i : ι) → Multiplicative (ZMod (p i ^ e i))))
  let E' : Q ≃* F × D :=
    E.trans ((MulEquiv.piMultiplicative (fun _ : J => ℤ)).symm.prodCongr (MulEquiv.refl D))
  let free : Q →* F := (MonoidHom.fst F D).comp E'.toMonoidHom
  let tor : Q →* D := (MonoidHom.snd F D).comp E'.toMonoidHom
  let emb : F →* Q := E'.symm.toMonoidHom.comp (MonoidHom.inl F D)
  obtain ⟨g,hg⟩ := lift_free_hom f hf emb
  choose k hk using fun z : D => hf (E'.symm (1,z))
  let torsionLift (z : D) := if z = 1 then (1 : B) else k z
  have htor (z : D) : f (torsionLift z) = E'.symm (1,z) := by
    by_cases hz : z = 1
    · subst z
      rw [show torsionLift 1 = 1 from if_pos rfl, map_one]
      exact (map_one E'.symm).symm
    · simp [torsionLift,hz,hk]
  have htor1 : torsionLift 1 = 1 := if_pos rfl
  choose a ha using fun t : Q => hρ (g (free t))
  choose b hb using fun z : D => hρ (torsionLift z)
  let b' (z : D) := if z = 1 then (1 : H) else b z
  have hb' (z : D) : ρ (b' z) = torsionLift z := by
    by_cases hz : z = 1
    · subst z
      simp [b',htor1]
    · simp [b',hz,hb]
  let mathSection (v : Q) : B := g (free v) * torsionLift (tor v)
  have projMath (v : Q) : f (mathSection v) = v := by
    change f (g (free v) * torsionLift (tor v)) = v
    rw [map_mul,hg,htor]
    change E'.symm (free v,1) * E'.symm (1,tor v) = v
    rw [← map_mul]
    simpa [free,tor] using E'.symm_apply_apply v
  let Cost (v : Q) (r : ℕ) := IsWord T r v
  let selected (v : Q) : List Q := if h : ∃ n, Cost v n then (Nat.find_spec h).choose else []
  have hsel {v : Q} {R : ℕ} (hv : IsWord T R v) :
      (selected v).length ≤ R ∧ (∀ t ∈ selected v, t ∈ T) ∧ (selected v).prod = v := by
    have he : ∃ n, Cost v n := ⟨R,hv⟩
    simp only [selected,dif_pos he]
    rcases (Nat.find_spec he).choose_spec with ⟨hl,hm,hp⟩
    exact ⟨hl.trans (Nat.find_min' he hv),hm,hp⟩
  have hA (w : List Q) : ρ ((w.map a).prod) = g (free w.prod) := by
    induction w with
    | nil => simp
    | cons t w ih => simp [List.prod_cons,ha,ih]
  have cost1 : ∃ n, Cost 1 n := ⟨0,word_one T 0⟩
  let lift (v : Q) := if ∃ n, Cost v n then (if v = 1 then 1 else
    ((selected v).map a).prod * b' (tor v)) else (hρ (mathSection v)).choose
  have hLift (v : Q) : ρ (lift v) = mathSection v := by
    by_cases h : ∃ n, Cost v n
    · obtain ⟨R,hR⟩ := h
      by_cases hv : v = 1
      · subst v
        simp [lift,mathSection,htor1,cost1]
      · simp only [lift, if_pos (show ∃ n, Cost v n from ⟨R,hR⟩), if_neg hv]
        rw [map_mul,hA,(hsel hR).2.2,hb']
    · simpa only [lift, if_neg h] using (hρ (mathSection v)).choose_spec
  let B0 : Finset H := insert 1 (T.image a ∪ (Set.finite_range b').toFinset)
  let ds (q : D × D) := torsionLift (q.1*q.2) * (torsionLift q.2)⁻¹ * (torsionLift q.1)⁻¹
  let Ds := (Set.finite_range ds).toFinset
  refine ⟨⟨lift,by simp [lift,cost1],fun v => (congrArg f (hLift v)).trans (projMath v),
    B0,?_,Ds,?_⟩⟩
  · intro R v hv
    simp only [lift, if_pos (show ∃ n, Cost v n from ⟨R,hv⟩)]
    split_ifs with h1
    · exact word_one B0 _
    refine ⟨(selected v).map a ++ [b' (tor v)],?_,?_,by simp⟩
    · simpa only [List.length_append,List.length_map,List.length_singleton] using
        Nat.add_le_add_right (hsel hv).1 1
    · intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((hsel hv).2.1 _ hs)))
      · have ht' : t = b' (tor v) := List.mem_singleton.mp ht
        subst t
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ ((Set.finite_range b').mem_toFinset.mpr ⟨_,rfl⟩))
  · intro u v
    simp only [hLift,Ds,Set.Finite.mem_toFinset]
    refine ⟨(tor u,tor v),?_⟩
    simp only [ds,mathSection,map_mul,mul_inv_rev]
    have cancel (a b x y z : B) :
        x*y⁻¹*z⁻¹ = (a*b*x)*(y⁻¹*b⁻¹)*(z⁻¹*a⁻¹) := by
      calc
        _ = (a*a⁻¹)*(b*b⁻¹)*(x*y⁻¹*z⁻¹) := by simp
        _ = _ := by ac_rfl
    exact cancel _ _ _ _ _

end MetabelianHyperfinite
