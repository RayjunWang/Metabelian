import MetabelianProof.CoreLabels
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Int.Basic

set_option autoImplicit false

namespace MetabelianHyperfinite

open Set

section FinitelyGenerated

theorem fg_subgroup_of_fg_commGroup {B : Type*} [CommGroup B] [Group.FG B]
    (P : Subgroup B) : P.FG := by
  letI : AddGroup.FG (Additive B) := AddGroup.fg_def.mpr
    ((Subgroup.fg_iff_add_fg (⊤ : Subgroup B)).mp (Group.fg_def.mp inferInstance))
  letI : Module.Finite ℤ (Additive B) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have hp : P.toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  exact (Subgroup.fg_iff_add_fg P).mpr
    (by simpa using (Submodule.fg_iff_addSubgroup_fg P.toAddSubgroup.toIntSubmodule).mp hp)

theorem fg_of_le_fg_commGroup {B : Type*} [CommGroup B]
    {P Q : Subgroup B} (hPQ : P ≤ Q) (hQ : Q.FG) : P.FG := by
  letI : Group.FG Q := (Group.fg_iff_subgroup_fg Q).mpr hQ
  let K := P.comap Q.subtype
  have hK : K.FG := fg_subgroup_of_fg_commGroup K
  have hm : K.map Q.subtype = P := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,hPQ hx⟩,hx,rfl⟩
  rw [← hm]
  classical
  obtain ⟨T,hT⟩ := hK
  exact ⟨T.image Q.subtype, by rw [← hT, Q.subtype.map_closure, Finset.coe_image]⟩

private theorem countable_fg_subgroups (B : Type*) [Group B] [Countable B] :
    Countable {D : Subgroup B // D.FG} := by
  let f (t : Finset B) : {D : Subgroup B // D.FG} := ⟨Subgroup.closure (t : Set B), ⟨t,rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨D,⟨t,ht⟩⟩
    exact ⟨t,Subtype.ext ht⟩
  exact hf.countable

end FinitelyGenerated

namespace QuotientStages

variable {G : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
variable [IsMulCommutative (G ⧸ A)]

/-- Countability and commutativity give the increasing finite-generation stages
and the stagewise subgroup codes used in the construction. -/
noncomputable def ofCountable (A : Subgroup G) [A.Normal] [IsMulCommutative (G ⧸ A)] :
    QuotientStages G A := by
  classical
  let B := G ⧸ A
  letI : Countable B := (QuotientGroup.mk'_surjective A).countable
  letI : CommGroup B := { (inferInstance : Group B) with mul_comm := mul_comm' }
  let e : ℕ → B := Classical.choose (exists_surjective_nat B)
  have he : Function.Surjective e := Classical.choose_spec (exists_surjective_nat B)
  let S (n : ℕ) := (Finset.range (n+1)).image e
  let stage (n : ℕ) := Subgroup.closure (S n : Set B)
  have hfg (n : ℕ) : (stage n).FG := ⟨S n,rfl⟩
  have hStageSub (n : ℕ) (P : {K : Subgroup B // K ≤ stage n}) : P.val.FG :=
    fg_of_le_fg_commGroup P.property (hfg n)
  have hcount (n : ℕ) : Countable {K : Subgroup B // K ≤ stage n} := by
    letI := countable_fg_subgroups B
    exact Function.Injective.countable
      (f := fun P : {K : Subgroup B // K ≤ stage n} => (⟨P.val,hStageSub n P⟩ : {D : Subgroup B // D.FG}))
      (fun _ _ h => Subtype.ext (congrArg (fun P : {D : Subgroup B // D.FG} => P.val) h))
  let code (n : ℕ) : {K : Subgroup B // K ≤ stage n} → ℕ :=
    letI := hcount n
    Classical.choose (exists_injective_nat _)
  have code_inj (n : ℕ) : Function.Injective (code n) := by
    letI := hcount n
    exact Classical.choose_spec (exists_injective_nat _)
  let generators (n : ℕ) (P : {K : Subgroup B // K ≤ stage n}) : List B :=
    if P.val = ⊥ then [] else (Classical.choose (hStageSub n P)).toList
  refine {
    stage := stage
    increasing := ?_
    exhaustive := ?_
    finitelyGenerated := hfg
    code := fun n P => code n P + 1
    positiveCode := by intros; omega
    injectiveCode := fun n x y h => code_inj n (Nat.add_right_cancel h)
    generators := generators
    generate := ?_
    generatorsBottom := fun n => by simp [generators] }
  · intro n m hnm
    apply Subgroup.closure_mono
    intro x hx
    exact Finset.mem_image.mpr (by
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hx
      exact ⟨i,Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (Nat.succ_le_succ hnm)),he⟩)
  · intro q
    obtain ⟨n,rfl⟩ := he q
    exact ⟨n,Subgroup.subset_closure (Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self n)))⟩
  · intro n P
    by_cases hb : P.val = ⊥
    · simp [generators,hb]
    · have he : {q | q ∈ generators n P} = ((Classical.choose (hStageSub n P) : Finset B) : Set B) := by
        ext q
        simp [generators,hb]
      rw [he]
      exact Classical.choose_spec (hStageSub n P)

variable (Q : QuotientStages G A)
variable {X : Type*} [MulAction G X]

theorem kernel_le_ambient (n : ℕ) : A ≤ Q.ambient n := by
  intro g hg
  change QuotientGroup.mk' A g ∈ Q.stage n
  have he : QuotientGroup.mk' A g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
  rw [he]
  exact (Q.stage n).one_mem

theorem ambient_mono : Monotone Q.ambient :=
  fun _ _ h g hg => Q.increasing h hg

theorem ambient_exhaustive (g : G) : ∃ n, g ∈ Q.ambient n :=
  Q.exhaustive (QuotientGroup.mk' A g)

private theorem projected_smul (x : X) (g : G) :
    (MulAction.stabilizer G (g • x)).map (QuotientGroup.mk' A) =
       (MulAction.stabilizer G x).map (QuotientGroup.mk' A) := by
  let π := QuotientGroup.mk' A
  have hincl (x : X) (g : G) : (MulAction.stabilizer G x).map π ≤
      (MulAction.stabilizer G (g • x)).map π := by
    rintro q ⟨u, hu, rfl⟩
    refine ⟨g*u*g⁻¹, ?_, ?_⟩
    · apply MulAction.mem_stabilizer_iff.mpr
      rw [mul_smul,inv_smul_smul,mul_smul,(MulAction.mem_stabilizer_iff.mp hu)]
    · rw [map_mul, map_mul, map_inv, mul_comm' (π g) (π u), mul_assoc, mul_inv_cancel, mul_one]
  exact le_antisymm (by simpa only [inv_smul_smul] using hincl (g • x) g⁻¹) (hincl x g)

theorem projectedStabilizer_smul' (n : ℕ) (x : X) (g : G) :
    Q.projectedStabilizer n (g • x) = Q.projectedStabilizer n x := by
  apply Subtype.ext
  simp only [projectedStabilizer, projected_smul]

theorem witness_of_univ (L : ProperIntegerLength G) (n : ℕ) (x : X) :
    ∃ b, Q.HasWitness L n Set.univ x b := by
  classical
  let π := QuotientGroup.mk' A
  have lift (T : List (G ⧸ A))
      (hT : ∀ q ∈ T, q ∈ (MulAction.stabilizer G x).map π) :
      ∃ w : List G, w.map π = T ∧ ∀ g ∈ w, g • x = x := by
    induction T with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons a T ih =>
      obtain ⟨g,hg,hp⟩ := hT a (by simp)
      obtain ⟨w,hw,hfix⟩ := ih (fun q hq => hT q (by simp [hq]))
      refine ⟨g::w, by simp only [List.map_cons,hp,hw], ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact MulAction.mem_stabilizer_iff.mp hg
      · exact hfix v hv
  have hgen (q : G ⧸ A) (hq : q ∈ Q.generators n (Q.projectedStabilizer n x)) :
      q ∈ (MulAction.stabilizer G x).map π := by
    have hmem : q ∈ Subgroup.closure {q | q ∈ Q.generators n (Q.projectedStabilizer n x)} :=
      Subgroup.subset_closure hq
    rw [Q.generate] at hmem
    exact hmem.2
  obtain ⟨w,hw,hfix⟩ := lift _ hgen
  refine ⟨w.toFinset.sup L.len, w, hw, fun g hg => ⟨mem_univ _, hfix g hg, ?_⟩⟩
  exact Finset.le_sup (f := L.len) (List.mem_toFinset.mpr hg)

theorem witness_at_stabilizerHeight (L : ProperIntegerLength G) (n : ℕ) (x : X) :
    Q.HasWitness L n Set.univ x (Q.stabilizerHeight L n x) := by
  let W := {b | Q.HasWitness L n Set.univ x b}
  have hW : W.Nonempty := Q.witness_of_univ L n x
  have hMin : Q.HasWitness L n Set.univ x (sInf W) := csInf_mem hW
  obtain ⟨w,hw,hL⟩ := hMin
  refine ⟨w,hw,fun g hg => ?_⟩
  obtain ⟨hu,hfix,hlen⟩ := hL g hg
  exact ⟨hu,hfix,hlen.trans (le_max_right _ _)⟩

theorem stabilizerHeight_code_le (L : ProperIntegerLength G) (n : ℕ) (x : X) :
    Q.code n (Q.projectedStabilizer n x) ≤ Q.stabilizerHeight L n x := le_max_left _ _

theorem stabilizerHeight_le_height (L : ProperIntegerLength G) {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (x : X) : Q.stabilizerHeight L n x ≤ Q.height L m x :=
  Finset.le_sup (f := fun j => Q.stabilizerHeight L j x) (Finset.mem_Icc.mpr ⟨hn,hnm⟩)

theorem height_mono (L : ProperIntegerLength G) {n m : ℕ} (hnm : n ≤ m) :
    Q.height L n (X := X) ≤ Q.height L m := by
  intro x
  apply Finset.sup_le
  intro j hj
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
  exact Q.stabilizerHeight_le_height L h₁ (h₂.trans hnm) x

theorem witness_conjugate (L : ProperIntegerLength G) (n : ℕ) (W : Set G)
    (g : G) (x : X) {b : ℕ} (hb : Q.HasWitness L n W x b) :
    Q.HasWitness L n ((fun w => g*w*g⁻¹) '' W) (g • x) (b + 2*L.len g) := by
  rcases hb with ⟨w,hw,hW⟩
  let ψ (u : G) := g*u*g⁻¹
  refine ⟨w.map ψ, ?_, ?_⟩
  · rw [List.map_map]
    have he : ⇑(QuotientGroup.mk' A) ∘ ψ = ⇑(QuotientGroup.mk' A) := by
      funext u
      simp only [Function.comp_apply, ψ, map_mul, map_inv]
      rw [mul_comm' (QuotientGroup.mk' A g) (QuotientGroup.mk' A u),mul_assoc,mul_inv_cancel,mul_one]
    rw [he, hw, Q.projectedStabilizer_smul']
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    obtain ⟨hv',hfix,hlen⟩ := hW v hv
    refine ⟨⟨v,hv',rfl⟩,by simp only [ψ,mul_smul,inv_smul_smul,hfix],?_⟩
    have h₁ := L.len_mul g v
    have h₂ := L.len_mul (g*v) g⁻¹
    rw [L.len_inv] at h₂
    dsimp [ψ]
    omega

theorem stabilizerHeight_regular (L : ProperIntegerLength G) (n : ℕ) (x : X) (g : G) :
    Q.stabilizerHeight L n (g • x) ≤ Q.stabilizerHeight L n x + 2 * L.len g := by
  have hW := Q.witness_conjugate L n Set.univ g x (Q.witness_at_stabilizerHeight L n x)
  obtain ⟨w,hw,hL⟩ := hW
  have hUniv : Q.HasWitness L n Set.univ (g • x) (Q.stabilizerHeight L n x + 2*L.len g) :=
    ⟨w,hw,fun u hu => ⟨mem_univ _, (hL u hu).2⟩⟩
  unfold stabilizerHeight
  apply max_le
  · rw [Q.projectedStabilizer_smul']
    exact (Q.stabilizerHeight_code_le L n x).trans (Nat.le_add_right _ _)
  · exact csInf_le (OrderBot.bddBelow _) hUniv

theorem height_regular (L : ProperIntegerLength G) (m : ℕ) :
    HeightRegular L (Q.height L m (X := X)) := by
  intro g x
  apply Finset.sup_le
  intro n hn
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
  exact (Q.stabilizerHeight_regular L n x g).trans
    (Nat.add_le_add_right (Q.stabilizerHeight_le_height L h₁ h₂ x) _)

end QuotientStages
end MetabelianHyperfinite
