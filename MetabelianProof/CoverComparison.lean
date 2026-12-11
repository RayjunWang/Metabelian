import MetabelianProof.CoverCorrection
import MetabelianProof.FiniteDefectSection

set_option autoImplicit false
noncomputable section

namespace MetabelianHyperfinite

open Set PaletteWord
open scoped Pointwise IsMulCommutative

variable {G X : Type*} [Group G] [MulAction G X] {A : Subgroup G} [A.Normal]

namespace QuotientStages

def stageProjection (Q : QuotientStages G A) (n : ℕ) : Q.ambient n →* Q.stage n :=
  ((QuotientGroup.mk' A).comp (Q.ambient n).subtype).codRestrict (Q.stage n) fun x => x.prop

theorem stageProjection_surjective (Q : QuotientStages G A) (n : ℕ) :
    Function.Surjective (Q.stageProjection n) := by
  rintro ⟨u,hu⟩
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective A u
  refine ⟨⟨g,?_⟩,Subtype.ext hg⟩
  change QuotientGroup.mk' A g ∈ Q.stage n
  rwa [hg]

abbrev stageStabilizer (Q : QuotientStages G A) (n : ℕ) (P : Subgroup (G ⧸ A)) :
    Subgroup (Q.stage n) := P.comap (Q.stage n).subtype

end QuotientStages

namespace CoverComparison

private def SignedLetter (w : List G) (g : G) : Prop := g ∈ w ∨ g⁻¹ ∈ w

private theorem signed_inv {w : List G} {g : G} (hg : SignedLetter w g) :
    SignedLetter w g⁻¹ := by
  exact hg.elim (fun h => Or.inr (by simpa using h)) Or.inl

private theorem signed_prod_inv (w u : List G)
    (hw : ∀ g ∈ u, SignedLetter w g) :
    ∀ g ∈ (u.map fun h => h⁻¹).reverse, SignedLetter w g := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
  exact signed_inv (hw a ha)

private theorem lift_short_word (β : List (G ⧸ A)) {q : G ⧸ A}
    (hq : q ∈ Subgroup.closure {u | u ∈ β}) :
    ∃ r : ℕ, ∀ w : List G, w.map (QuotientGroup.mk' A) = β →
      ∃ u : List G, u.length ≤ r ∧ (∀ g ∈ u, SignedLetter w g) ∧
        QuotientGroup.mk' A u.prod = q := by
  induction hq using Subgroup.closure_induction with
  | mem q hq =>
    refine ⟨1,fun w hw => ?_⟩
    rw [← hw] at hq
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hq
    exact ⟨[g],by simp,by simp [SignedLetter,hg],by simp⟩
  | one =>
    exact ⟨0,fun _ _ => ⟨[],by simp,by simp,by simp⟩⟩
  | mul q q' _ _ iq iq' =>
    obtain ⟨r,hr⟩ := iq
    obtain ⟨r',hr'⟩ := iq'
    refine ⟨r+r',fun w hw => ?_⟩
    obtain ⟨u,hu,huS,huQ⟩ := hr w hw
    obtain ⟨v,hv,hvS,hvQ⟩ := hr' w hw
    exact ⟨u++v,by simpa using Nat.add_le_add hu hv,
      fun g hg => (List.mem_append.mp hg).elim (huS g) (hvS g),
      by rw [List.prod_append,map_mul,huQ,hvQ]⟩
  | inv q _ iq =>
    obtain ⟨r,hr⟩ := iq
    refine ⟨r,fun w hw => ?_⟩
    obtain ⟨u,hu,huS,huQ⟩ := hr w hw
    exact ⟨(u.map fun g => g⁻¹).reverse, by simpa using hu,
      signed_prod_inv w u huS, by rw [← List.prod_inv_reverse,map_inv,huQ]⟩

private theorem lift_finite_words (β : List (G ⧸ A)) (F : Finset (G ⧸ A)) :
    ∃ r : ℕ, ∀ q ∈ F, q ∈ Subgroup.closure {u | u ∈ β} →
      ∀ w : List G, w.map (QuotientGroup.mk' A) = β →
        ∃ u : List G, u.length ≤ r ∧ (∀ g ∈ u, SignedLetter w g) ∧
          QuotientGroup.mk' A u.prod = q := by
  classical
  have h (q : G ⧸ A) : ∃ r : ℕ, q ∈ Subgroup.closure {u | u ∈ β} →
      ∀ w : List G, w.map (QuotientGroup.mk' A) = β →
        ∃ u : List G, u.length ≤ r ∧ (∀ g ∈ u, SignedLetter w g) ∧
          QuotientGroup.mk' A u.prod = q := by
    by_cases hq : q ∈ Subgroup.closure {u | u ∈ β}
    · obtain ⟨r,hr⟩ := lift_short_word β hq
      exact ⟨r,fun _ => hr⟩
    · exact ⟨0,fun h => (hq h).elim⟩
  choose r hr using h
  refine ⟨F.sup r,fun q hq hP w hw => ?_⟩
  obtain ⟨u,hu,hS,hπ⟩ := hr q hP w hw
  exact ⟨u,hu.trans (Finset.le_sup (f := r) hq),hS,hπ⟩

private def BoundedWord (D : Set G) (r : ℕ) (g : G) : Prop :=
  ∃ w : List G, w.length ≤ r ∧ (∀ t ∈ w, t ∈ D) ∧ w.prod = g

private theorem boundedWord_mono {D E : Set G} {r s : ℕ} {g : G}
    (hD : D ⊆ E) (hrs : r ≤ s) (h : BoundedWord D r g) : BoundedWord E s g := by
  obtain ⟨w,hw,hmem,hg⟩ := h
  exact ⟨w,hw.trans hrs,fun t ht => hD (hmem t ht),hg⟩

private theorem boundedWord_mul {D : Set G} {r s : ℕ} {a b : G}
    (ha : BoundedWord D r a) (hb : BoundedWord D s b) : BoundedWord D (r+s) (a*b) := by
  obtain ⟨w,hw,hwD,rfl⟩ := ha
  obtain ⟨v,hv,hvD,rfl⟩ := hb
  exact ⟨w++v,by simpa using Nat.add_le_add hw hv,
    fun g hg => (List.mem_append.mp hg).elim (hwD g) (hvD g),List.prod_append⟩

private theorem boundedWord_inv {D : Set G} {r : ℕ} {a : G}
    (hD : ∀ ⦃g⦄, g ∈ D → g⁻¹ ∈ D) (ha : BoundedWord D r a) : BoundedWord D r a⁻¹ := by
  obtain ⟨w,hw,hwD,rfl⟩ := ha
  refine ⟨(w.map fun g => g⁻¹).reverse,by simpa using hw,?_,(List.prod_inv_reverse w).symm⟩
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
  exact hD (hwD _ ha)

theorem len_prod_le (L : ProperIntegerLength G) (a : ℕ) (w : List G)
    (h : ∀ g ∈ w, L.len g ≤ a) : L.len w.prod ≤ a*w.length := by
  induction w with
  | nil => simp [L.len_one]
  | cons g w ih =>
    have h₁ := L.len_mul g w.prod
    have h₂ := h g List.mem_cons_self
    have h₃ := ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    simp only [List.prod_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem len_of_boundedWord (L : ProperIntegerLength G) {D : Set G} {a r : ℕ} {g : G}
    (h : BoundedWord D r g) (hD : ∀ t ∈ D, L.len t ≤ a) : L.len g ≤ a*r := by
  obtain ⟨w,hw,hwD,rfl⟩ := h
  exact (len_prod_le L a w fun t ht => hD _ (hwD t ht)).trans (Nat.mul_le_mul_left _ hw)

private theorem fixing_prod (w : List G) (x : X) (h : ∀ g ∈ w, g • x = x) : w.prod • x = x := by
  induction w with
  | nil => simp
  | cons g w ih =>
    rw [List.prod_cons, mul_smul, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    exact h g List.mem_cons_self

/-- For a fixed finite set of test moves, bounded stabilizer witnesses give
uniformly bounded horizontal replacements whenever the projected move lies
in the projected stabilizer. -/
theorem exists_finite_witnessRepairs (L : ProperIntegerLength G)
    (P : Subgroup (G ⧸ A)) (β : List (G ⧸ A))
    (hP : Subgroup.closure {q | q ∈ β} = P) (F : Finset G) :
    ∃ B : ℕ, ∀ (x : X) (a : ℕ) (w : List G), w.map (QuotientGroup.mk' A) = β →
      (∀ g ∈ w, g • x = x ∧ L.len g ≤ a) →
      ∀ g ∈ F, QuotientGroup.mk' A g ∈ P →
        ∃ y ∈ A, y • x = g • x ∧ L.len y ≤ L.len g + B*a := by
  classical
  obtain ⟨B,hB⟩ := lift_finite_words β (F.image (QuotientGroup.mk' A))
  refine ⟨B,fun x a w hw hwfix g hg hgP => ?_⟩
  obtain ⟨u,hu,hLetter,huπ⟩ := hB _ (Finset.mem_image_of_mem _ hg) (hP.symm ▸ hgP) w hw
  have hWord (z : G) (hz : z ∈ u) : z • x = x ∧ L.len z ≤ a := by
    rcases hLetter z hz with hz|hz
    · exact hwfix z hz
    · obtain ⟨hfix,hlen⟩ := hwfix _ hz
      exact ⟨by calc
        z • x = z • (z⁻¹ • x) := congrArg (fun q : X => z • q) hfix.symm
        _ = x := smul_inv_smul _ _, by simpa only [L.len_inv] using hlen⟩
  have huX := fixing_prod u x (fun z hz => (hWord z hz).1)
  have huLen := (len_prod_le L a u fun z hz => (hWord z hz).2).trans (Nat.mul_le_mul_left _ hu)
  refine ⟨g*u.prod⁻¹,(QuotientGroup.eq_one_iff _).mp ?_,?_,?_⟩
  · change QuotientGroup.mk' A (g*u.prod⁻¹) = 1
    rw [map_mul,map_inv,huπ,mul_inv_cancel]
  · have huInv : u.prod⁻¹ • x = x := by
      calc
        _ = u.prod⁻¹ • (u.prod • x) := congrArg (fun z : X => u.prod⁻¹ • z) huX.symm
        _ = _ := inv_smul_smul _ _
    rw [mul_smul,huInv]
  · refine (L.len_mul _ _).trans (Nat.add_le_add_left ?_ _)
    simpa only [L.len_inv,Nat.mul_comm B a] using huLen

/-- A finite list of projected displacements needs only boundedly many
witness letters to correct them. -/
private theorem exists_word_correctors [IsMulCommutative (G ⧸ A)]
    (L : ProperIntegerLength G) {H : Subgroup G}
    (D W : Set G) (hD : Controlled A H D)
    (hInv : ∀ ⦃g⦄, g ∈ D → g⁻¹ ∈ D) (hWD : W ⊆ D)
    (P : Subgroup (G ⧸ A)) (β : List (G ⧸ A)) (hP : Subgroup.closure {q | q ∈ β} = P)
    (F : Finset (G ⧸ A)) :
    ∃ c j : ℕ, 1 ≤ c ∧
      ∀ (w : List G) (x : X) (a r : ℕ) (b τ : G),
        w.map (QuotientGroup.mk' A) = β →
        (∀ g ∈ w, g ∈ W ∧ g • x = x ∧ L.len g ≤ a) →
        BoundedWord D r b → BoundedWord D r τ →
        QuotientGroup.mk' A b ∈ F → QuotientGroup.mk' A b ∈ P →
        ∃ y ∈ horizontalSubgroup A L (c*(r+1)),
          L.len y ≤ L.len b + 2*L.len τ + j*a ∧ y • (τ • x) = b • (τ • x) := by
  obtain ⟨c,hc,hcontrolled⟩ := controlled_horizontal_word L D hD
  obtain ⟨j,hj⟩ := lift_finite_words β F
  refine ⟨c*(j+3),j,one_le_mul_of_one_le_of_one_le hc (by omega),
    fun w x a r b τ hw hW hb hτ hbF hbP => ?_⟩
  obtain ⟨u,hu,huS,huP⟩ := hj _ hbF (hP.symm ▸ hbP) w hw
  have hLetters (g : G) (hg : g ∈ u) : g ∈ D ∧ g • x = x ∧ L.len g ≤ a := by
    rcases huS g hg with hg'|hg'
    · exact ⟨hWD (hW g hg').1,(hW g hg').2⟩
    · obtain ⟨hmem,hfix,hlen⟩ := hW _ hg'
      exact ⟨by simpa only [inv_inv] using hInv (hWD hmem),
        by calc
          g • x = g • (g⁻¹ • x) := congrArg (fun z : X => g • z) hfix.symm
          _ = x := smul_inv_smul _ _, by simpa only [L.len_inv] using hlen⟩
  have hWord : BoundedWord D j u.prod := ⟨u,hu,fun g hg => (hLetters g hg).1,rfl⟩
  have hProd := fixing_prod u x (fun g hg => (hLetters g hg).2.1)
  have hLen := (len_prod_le L a u fun g hg => (hLetters g hg).2.2).trans (Nat.mul_le_mul_left _ hu)
  have hWord' := boundedWord_mul
    (boundedWord_mul (boundedWord_mul hb hτ) (boundedWord_inv hInv hWord)) (boundedWord_inv hInv hτ)
  obtain ⟨v,hv,vD,vEq⟩ := hWord'
  obtain ⟨hA,hfix⟩ := corrected_move x b τ u.prod hProd huP
  have hv' : v.length+1 ≤ (j+3)*(r+1) := by
    rw [Nat.mul_succ,Nat.add_mul]
    omega
  have hyv : b*τ*u.prod⁻¹*τ⁻¹ ∈ horizontalSubgroup A L (c*(v.length+1)) :=
    vEq ▸ hcontrolled v vD (vEq.symm ▸ hA)
  have h₁ := L.len_mul (b*τ*u.prod⁻¹) τ⁻¹
  have h₂ := L.len_mul (b*τ) u.prod⁻¹
  have h₃ := L.len_mul b τ
  rw [L.len_inv] at h₁ h₂
  refine ⟨_, ?_, ?_, hfix⟩
  · rw [Nat.mul_assoc]
    exact horizontalSubgroup_mono L (Nat.mul_le_mul_left _ hv') hyv
  · rw [Nat.mul_comm j a]
    omega

end CoverComparison

namespace QuotientStages

abbrev StageQuotient (Q : QuotientStages G A) (n : ℕ) (P : Subgroup (G ⧸ A))
    [IsMulCommutative (G ⧸ A)] := (Q.stage n) ⧸ Q.stageStabilizer n P

def stageQuotientProjection [IsMulCommutative (G ⧸ A)]
    (Q : QuotientStages G A) (n : ℕ) (P : Subgroup (G ⧸ A)) :
    Q.ambient n →* Q.StageQuotient n P :=
  (QuotientGroup.mk' (Q.stageStabilizer n P)).comp (Q.stageProjection n)

theorem ambient_contains_kernel (Q : QuotientStages G A) (n : ℕ) : A ≤ Q.ambient n := by
  intro g hg
  change QuotientGroup.mk' A g ∈ Q.stage n
  rw [show QuotientGroup.mk' A g = 1 from (QuotientGroup.eq_one_iff g).mpr hg]
  exact Subgroup.one_mem _

private theorem controlled_projection_finite (Q : QuotientStages G A) (n : ℕ)
    {C : Set G} (hC : Controlled A (Q.ambient n) C) :
    ((QuotientGroup.mk' A) '' C).Finite := by
  obtain ⟨D,hDA,_,F,hF,_,hCF⟩ := hC
  refine (hF.image (QuotientGroup.mk' A)).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨d,hd,f,hf,rfl⟩ := hCF hg
  refine ⟨f,hf,?_⟩
  rw [map_mul,show QuotientGroup.mk' A d = 1 from (QuotientGroup.eq_one_iff d).mpr (hDA hd),
    one_mul]

/-- The two slot comparisons with a common horizontal generator radius, fixed
before the actual label and stabilizer-witness length bounds. -/
structure StageComparisons [IsMulCommutative (G ⧸ A)]
    (Q : QuotientStages G A) (L : ProperIntegerLength G) (n : ℕ)
    (P : Subgroup (G ⧸ A)) (hP : P ≤ Q.stage n) (C W : Set G)
    (T : Finset (Q.StageQuotient n P)) (X : Type*) [MulAction G X] where
  lift : Q.StageQuotient n P → Q.ambient n
  lift_one : lift 1 = 1
  projects : ∀ v, Q.stageQuotientProjection n P (lift v) = v
  slope : ℕ
  slope_pos : 1 ≤ slope
  lengthBound : ℕ → ℕ → ℕ
  first : ∀ (R a : ℕ) (x : X), Q.projectedStabilizer n x = ⟨P,hP⟩ →
    Q.HasWitness L n W x a → ∀ (g : Q.ambient n), g.val ∈ C → L.len g.val ≤ a →
    ∀ v, IsWord T R v → IsWord T R (v*(Q.stageQuotientProjection n P g)⁻¹) →
      ∃ y ∈ horizontalSubgroup A L (slope*(R+1)), L.len y ≤ lengthBound R a ∧
        y • ((lift v).val • x) = (lift (v*(Q.stageQuotientProjection n P g)⁻¹)).val • (g.val • x)
  second : ∀ (R a : ℕ) (x : X), Q.projectedStabilizer n x = ⟨P,hP⟩ →
    Q.HasWitness L n W x a → ∀ u v, IsWord T R u → IsWord T R v → IsWord T R (u*v) →
      ∃ y ∈ horizontalSubgroup A L (slope*(R+1)), L.len y ≤ lengthBound R a ∧
        y • ((lift u).val • ((lift v).val • x)) = (lift (u*v)).val • x

open CoverComparison in
set_option maxHeartbeats 2000000 in
theorem exists_stageComparisons [IsMulCommutative (G ⧸ A)]
    (Q : QuotientStages G A) (L : ProperIntegerLength G) (n : ℕ)
    (P : Subgroup (G ⧸ A)) (hP : P ≤ Q.stage n) (C W : Set G)
    (hC : Controlled A (Q.ambient n) C) (hW : Controlled A (Q.ambient n) W)
    (T : Finset (Q.StageQuotient n P)) : Nonempty (Q.StageComparisons L n P hP C W T X) := by
  classical
  let ρ := Q.stageProjection n
  let f := QuotientGroup.mk' (Q.stageStabilizer n P)
  let Λ := Q.StageQuotient n P
  letI : Group.FG (Q.stage n) := (Group.fg_iff_subgroup_fg (Q.stage n)).mpr (Q.finitelyGenerated n)
  letI : Group.FG Λ := Group.fg_of_surjective (QuotientGroup.mk'_surjective (Q.stageStabilizer n P))
  obtain ⟨s⟩ := exists_finiteDefectSection ρ (Q.stageProjection_surjective n) f
    (QuotientGroup.mk'_surjective _) T
  let σ (v : Λ) : G := (s.lift v).val
  let π : G →* G ⧸ A := QuotientGroup.mk' A
  let ι : Q.stage n →* G ⧸ A := (Q.stage n).subtype
  let S := s.letters.image ((Q.ambient n).subtype)
  let B := (C ∪ W ∪ (S : Set G))
  let D := B ∪ B⁻¹
  have hB : Controlled A (Q.ambient n) B := (hC.union hW).union
    (Controlled.of_finite S.finite_toSet (by
      intro g hg
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hg
      exact v.prop))
  have hD : Controlled A (Q.ambient n) D := hB.union hB.inv
  have hInv : ∀ ⦃g⦄, g ∈ D → g⁻¹ ∈ D := by
    intro g hg
    rcases hg with h|h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  let δ (u : G ⧸ A) : Λ := if h : u ∈ Q.stage n then f ⟨u,h⟩ else 1
  let F₀ := (Q.controlled_projection_finite n hC).toFinset
  let F₁ := s.defects.image ι
  let F₂ := F₀.image (fun b => b*(π (σ (δ b)))⁻¹)
  let F := F₁ ∪ F₁⁻¹ * F₂
  let β := Q.generators n ⟨P,hP⟩
  obtain ⟨c,j,hc,hfix⟩ := exists_word_correctors L D W hD hInv
    (fun _ hg => Or.inl (Or.inl (Or.inr hg))) P β (Q.generate n ⟨P,hP⟩) F
      (X := X)
  let M := S.sup L.len
  let bound (R a : ℕ) := 7*(M*(R+1)) + (j+1)*a
  have hWordS {R : ℕ} {v : Λ} (hv : IsWord T R v) :
      BoundedWord (S : Set G) (R+1) (σ v) :=
    word_map (Q.ambient n).subtype (fun g hg => Finset.mem_image_of_mem _ hg) (s.words R v hv)
  have hsword {R : ℕ} {v : Λ} (hv : IsWord T R v) : BoundedWord D (R+1) (σ v) :=
    boundedWord_mono (fun _ hg => Or.inl (Or.inr hg)) le_rfl (hWordS hv)
  have hslen {R : ℕ} {v : Λ} (hv : IsWord T R v) : L.len (σ v) ≤ M*(R+1) :=
    len_of_boundedWord L (hWordS hv) (fun _ hg => Finset.le_sup hg)
  have run (R a : ℕ) (x : X) (hx : Q.projectedStabilizer n x = ⟨P,hP⟩)
      (hWx : Q.HasWitness L n W x a) (b τ : Q.ambient n)
      (hb : BoundedWord D (3*(R+1)) b.val) (hτ : BoundedWord D (3*(R+1)) τ.val)
      (hbF : π b.val ∈ F) (hbQ : f (ρ b) = 1)
      (hblen : L.len b.val + 2*L.len τ.val + j*a ≤ bound R a) :
      ∃ y ∈ horizontalSubgroup A L ((4*c)*(R+1)), L.len y ≤ bound R a ∧
        y • (τ.val • x) = b.val • (τ.val • x) := by
    obtain ⟨w,hw,hwLetters⟩ := hWx
    rw [hx] at hw
    have hbP : π b.val ∈ P := (QuotientGroup.eq_one_iff (ρ b)).mp hbQ
    obtain ⟨y,hy,hylen,hyfix⟩ := hfix w x a (3*(R+1)) b.val τ.val hw hwLetters hb hτ hbF hbP
    have hMul : c*(3*(R+1)+1) ≤ (4*c)*(R+1) := by
      calc
        _ ≤ c*(4*(R+1)) := Nat.mul_le_mul_left c (by omega)
        _ = _ := by ring
    exact ⟨y,horizontalSubgroup_mono L hMul hy,hylen.trans hblen,hyfix⟩
  refine ⟨⟨s.lift,s.lift_one,s.projects,4*c,by omega,bound,?_,?_⟩⟩
  · intro R a x hx hWx g hg hglen v hv hV'
    let k := f (ρ g)
    let w := v*k⁻¹
    let b := s.lift w * g * (s.lift v)⁻¹
    let τ := s.lift v
    have hwv : w*k = v := by
      change (v*k⁻¹)*k = v
      rw [mul_assoc,inv_mul_cancel,mul_one]
    have hgword : BoundedWord D 1 g.val :=
      ⟨[g.val],by simp,by simpa using (show g.val ∈ D from Or.inl (Or.inl (Or.inl hg))),by simp⟩
    have hb : BoundedWord D (3*(R+1)) b.val := by
      change BoundedWord D _ (σ w * g.val * (σ v)⁻¹)
      exact boundedWord_mono (fun _ h => h) (by omega)
        (boundedWord_mul (boundedWord_mul (hsword hV') hgword) (boundedWord_inv hInv (hsword hv)))
    have hτ := boundedWord_mono (fun _ h => h) (by omega : R+1 ≤ 3*(R+1)) (hsword hv)
    have hDef : π (σ v) * (π (σ k))⁻¹ * (π (σ w))⁻¹ ∈ F₁ := by
      refine Finset.mem_image.mpr ⟨ρ (s.lift (w*k)) * (ρ (s.lift k))⁻¹ * (ρ (s.lift w))⁻¹,
        s.defect_mem w k,?_⟩
      simp only [map_mul,map_inv,hwv]
      rfl
    have hGc : π g.val * (π (σ k))⁻¹ ∈ F₂ := by
      refine Finset.mem_image.mpr ⟨π g.val,?_ ,?_⟩
      · exact (Set.Finite.mem_toFinset _).mpr ⟨g.val,hg,rfl⟩
      · have hδ : δ (π g.val) = k := dif_pos g.prop
        rw [hδ]
    have hπEq : π b.val =
        (π (σ v) * (π (σ k))⁻¹ * (π (σ w))⁻¹)⁻¹ * (π g.val * (π (σ k))⁻¹) := by
      change π (σ w * g.val * (σ v)⁻¹) = _
      simp only [map_mul,map_inv,mul_inv_rev,inv_inv]
      calc
        _ = (π (σ k) * (π (σ k))⁻¹) * (π (σ w) * π g.val * (π (σ v))⁻¹) := by simp
        _ = _ := by ac_rfl
    have hbF : π b.val ∈ F := by
      apply Finset.mem_union_right
      exact Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨_,hDef,rfl⟩,_,hGc,hπEq.symm⟩
    have hbQ : f (ρ b) = 1 := by
      simp only [b,map_mul,map_inv,s.projects]
      change (v*k⁻¹)*k*v⁻¹ = (1 : Λ)
      rw [hwv,mul_inv_cancel]
    have hbound : L.len b.val + 2*L.len τ.val + j*a ≤ bound R a := by
      have h₁ := L.len_mul (σ w*g.val) (σ v)⁻¹
      have h₂ := L.len_mul (σ w) g.val
      have h₃ : L.len (σ w) ≤ M*(R+1) := hslen hV'
      have h₄ := hslen hv
      rw [L.len_inv] at h₁
      change L.len (σ w*g.val*(σ v)⁻¹) + 2*L.len (σ v) + j*a ≤ _
      dsimp only [bound]
      rw [Nat.add_mul,one_mul]
      omega
    obtain ⟨y,hy,hyl,hyx⟩ := run R a x hx hWx b τ hb hτ hbF hbQ hbound
    refine ⟨y,hy,hyl,hyx.trans ?_⟩
    change (σ w*g.val*(σ v)⁻¹) • (σ v • x) = σ w • (g.val • x)
    simp [mul_smul]
  · intro R a x hx hWx u v hu hv huv
    let b := s.lift (u*v) * (s.lift v)⁻¹ * (s.lift u)⁻¹
    let τ := s.lift u * s.lift v
    have hb : BoundedWord D (3*(R+1)) b.val := by
      change BoundedWord D _ (σ (u*v)*(σ v)⁻¹*(σ u)⁻¹)
      exact boundedWord_mono (fun _ h => h) (by omega)
        (boundedWord_mul (boundedWord_mul (hsword huv) (boundedWord_inv hInv (hsword hv)))
          (boundedWord_inv hInv (hsword hu)))
    have hτ : BoundedWord D (3*(R+1)) τ.val := by
      change BoundedWord D _ (σ u*σ v)
      exact boundedWord_mono (fun _ h => h) (by omega) (boundedWord_mul (hsword hu) (hsword hv))
    have hbF : π b.val ∈ F := by
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨_,s.defect_mem u v,?_⟩
      simp only [b,map_mul,map_inv]
      rfl
    have hbQ : f (ρ b) = 1 := by
      simp only [b,map_mul,map_inv,s.projects]
      rw [mul_assoc u v v⁻¹,mul_inv_cancel,mul_one,mul_inv_cancel]
    have hbound : L.len b.val + 2*L.len τ.val + j*a ≤ bound R a := by
      have h₁ := L.len_mul (σ (u*v)*(σ v)⁻¹) (σ u)⁻¹
      have h₂ := L.len_mul (σ (u*v)) (σ v)⁻¹
      have h₃ := L.len_mul (σ u) (σ v)
      have h₄ := hslen hu
      have h₅ := hslen hv
      have h₆ := hslen huv
      rw [L.len_inv] at h₁ h₂
      change L.len (σ (u*v)*(σ v)⁻¹*(σ u)⁻¹) + 2*L.len (σ u*σ v) + j*a ≤ _
      dsimp only [bound]
      rw [Nat.add_mul,one_mul]
      omega
    obtain ⟨y,hy,hyl,hyx⟩ := run R a x hx hWx b τ hb hτ hbF hbQ hbound
    rw [show τ.val • x = σ u • (σ v • x) from mul_smul _ _ _] at hyx
    refine ⟨y,hy,hyl,hyx.trans ?_⟩
    change (σ (u*v)*(σ v)⁻¹*(σ u)⁻¹) • (σ u • (σ v • x)) = σ (u*v) • x
    simp [mul_smul]

theorem StageComparisons.orbit_separated [IsMulCommutative (G ⧸ A)]
    {Q : QuotientStages G A} {L : ProperIntegerLength G} {n : ℕ}
    {P : Subgroup (G ⧸ A)} {hP : P ≤ Q.stage n} {C W : Set G}
    {T : Finset (Q.StageQuotient n P)} (S : Q.StageComparisons L n P hP C W T X)
    (x : X) (hx : Q.projectedStabilizer n x = ⟨P,hP⟩)
    (u v : Q.StageQuotient n P) (hu : u ≠ 1) :
    ¬ moveRel (A : Set G) ((S.lift v).val • x) ((S.lift u).val • ((S.lift v).val • x)) := by
  rintro ⟨a,ha,he⟩
  let o := (S.lift v).val
  let g := (S.lift u).val
  let t := o⁻¹*a⁻¹*g*o
  let π : G →* G ⧸ A := QuotientGroup.mk' A
  have hFix : t • x = x := by
    change (o⁻¹*a⁻¹*g*o) • x = x
    simp only [mul_smul]
    change a • (o • x) = g • (o • x) at he
    rw [← he,inv_smul_smul,inv_smul_smul]
  have hProj : π t = π g := by
    change π (o⁻¹*a⁻¹*g*o) = π g
    simp only [map_mul,map_inv,show π a = 1 from (QuotientGroup.eq_one_iff a).mpr ha,
      inv_one,mul_one]
    calc
      _ = (π o)⁻¹ * π o * π g := by ac_rfl
      _ = _ := by simp
  have hfixP : π t ∈ (Q.projectedStabilizer n x).val := by
    refine ⟨?_,⟨t,hFix,rfl⟩⟩
    rw [hProj]
    exact (S.lift u).prop
  rw [hx,hProj] at hfixP
  apply hu
  rw [← S.projects u]
  exact (QuotientGroup.eq_one_iff (Q.stageProjection n (S.lift u))).mpr hfixP

end QuotientStages
end MetabelianHyperfinite
