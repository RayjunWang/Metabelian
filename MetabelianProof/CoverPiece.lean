import MetabelianProof.CoverCut
import MetabelianProof.CoverRepair
import MetabelianProof.CoverGlobal
import MetabelianProof.CoverComparison
import MetabelianProof.CoverPaletteRun
import MetabelianProof.QuotientDAD

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MetabelianHyperfinite

open Set LocalHirschHyperfinite ChartModel PaletteWord
open scoped IsMulCommutative

variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
variable [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]
variable {A : Subgroup G} [A.Normal] [IsMulCommutative A] [IsMulCommutative (G ⧸ A)]

private theorem bounded_horizontal_word_radius (L : ProperIntegerLength G) (r a : ℕ) :
    ∃ ℓ : ℕ, ∀ g ∈ horizontalSubgroup A L r, L.len g ≤ a → IsWord (generators A L r) ℓ g := by
  classical
  let T := (L.finite_ball a).toFinset.filter (· ∈ horizontalSubgroup A L r)
  have hWord (g : (T : Set G)) : ∃ ℓ, IsWord (generators A L r) ℓ g.val :=
    (exists_isWord_iff_mem_closure (fun {_} h => generators_inv A L r h) g.val).mpr
      (Finset.mem_filter.mp g.property).2
  choose b hb using hWord
  refine ⟨T.attach.sup b,fun g hg hlen => ?_⟩
  let gg : (T : Set G) := ⟨g,Finset.mem_filter.mpr ⟨(L.finite_ball a).mem_toFinset.mpr hlen,hg⟩⟩
  exact word_mono (fun _ h => h) (Finset.le_sup (f := b) (Finset.mem_attach T gg)) (hb gg)

private theorem controlled_quotient_image (Q : QuotientStages G A) (n : ℕ)
    (P : Subgroup (G ⧸ A)) (C : Set G) (hC : Controlled A (Q.ambient n) C)
    (π : G → Q.StageQuotient n P)
    (hπ : ∀ g (hg : g ∈ Q.ambient n), π g = Q.stageQuotientProjection n P ⟨g,hg⟩) :
    (π '' C).Finite := by
  obtain ⟨D,hDA,_,F,hF,hFH,hCF⟩ := hC
  apply (hF.image π).subset
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := hCF hg
  have huH := Q.kernel_le_ambient n (hDA hu)
  refine ⟨v,hv,?_⟩
  rw [hπ v (hFH hv), hπ (u*v) ((Q.ambient n).mul_mem huH (hFH hv))]
  have hU : Q.stageProjection n ⟨u,huH⟩ = 1 := Subtype.ext ((QuotientGroup.eq_one_iff _).mpr (hDA hu))
  have he : (⟨u*v,(Q.ambient n).mul_mem huH (hFH hv)⟩ : Q.ambient n) = ⟨u,huH⟩ * ⟨v,hFH hv⟩ := rfl
  have hU' : Q.stageQuotientProjection n P ⟨u,huH⟩ = 1 := by
    change QuotientGroup.mk' (Q.stageStabilizer n P) (Q.stageProjection n ⟨u,huH⟩) = 1
    rw [hU,map_one]
  rw [he,map_mul,hU',one_mul]

/-- The chart plan, its horizontal subgroup and both family counts are chosen
on the fixed stabilizer stratum before any test or length bound is available. -/
theorem exists_stagePieceCover (cut : HasAbelianCut G X A)
    (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m)
    (P : {P : Subgroup (G ⧸ A) // P ≤ Q.stage n}) (C W : Set G)
    (hC : Controlled A (Q.ambient n) C) (hW : Controlled A (Q.ambient n) W)
    (hC₁ : 1 ∈ C) (hCinv : ∀ g ∈ C, g⁻¹ ∈ C) (d : ℕ)
    (hDAD : CompactClopenDADLE (Q.StageQuotient n P.val) d) :
    ∃ C' : Set G, Controlled A (Q.ambient n) C' ∧
      ∃ k : ℕ, 1 ≤ k ∧ StagePieceCover (X := X) Q L n m P C W C' d k := by
  classical
  let Γ := Q.StageQuotient n P.val
  letI : CommGroup Γ := inferInstanceAs (CommGroup (Q.StageQuotient n P.val))
  letI : Countable (G ⧸ A) := (QuotientGroup.mk'_surjective A).countable
  letI : Countable Γ := (QuotientGroup.mk'_surjective (Q.stageStabilizer n P.val)).countable
  letI : MeasurableSpace Γ := ⊤
  letI : DiscreteMeasurableSpace Γ := ⟨fun _ => trivial⟩
  let φ := Q.stageQuotientProjection n P.val
  let π (g : G) : Γ := if hg : g ∈ Q.ambient n then φ ⟨g,hg⟩ else 1
  have hπ (g : G) (hg : g ∈ Q.ambient n) : π g = φ ⟨g,hg⟩ := dif_pos hg
  have hCH := hC.subset_ambient (Q.kernel_le_ambient n)
  have hπinv (g : G) (hg : g ∈ C) : π g⁻¹ = (π g)⁻¹ := by
    rw [hπ _ ((Q.ambient n).inv_mem (hCH hg)),hπ _ (hCH hg)]
    exact map_inv φ ⟨g,hCH hg⟩
  have hπ₁ : π 1 = 1 := (hπ 1 (Q.ambient n).one_mem).trans (map_one φ)
  let K := (controlled_quotient_image Q n P.val C hC π hπ).toFinset
  have hK₀ (v : Γ) : v ∈ K ↔ v ∈ π '' C := Set.Finite.mem_toFinset _
  have hK₁ : (1 : Γ) ∈ K := (hK₀ 1).mpr ⟨1,hC₁,hπ₁⟩
  have hKinv : SymmetricMoves K := by
    intro v hv
    obtain ⟨g,hg,rfl⟩ := (hK₀ v).mp hv
    exact (hK₀ _).mpr ⟨g⁻¹,hCinv g hg,hπinv g hg⟩
  obtain ⟨rule⟩ := exists_rules (fun _ : Layer Γ => 0) K hKinv hK₁ d hDAD
  obtain ⟨comp⟩ := Q.exists_stageComparisons (X := X) L n P.val P.property C W hC hW rule.chartMoves
  let σ (v : Γ) : G := (comp.lift v).val
  obtain ⟨plan⟩ := ChartModel.Rules.exists_horizontalPlan A rule L σ comp.slope (X := X)
  let V := ball rule.chartMoves plan.R
  have hV : V.Nonempty := ⟨1,(mem_ball _ _ _).mpr (word_one _ _)⟩
  let r := comp.slope*(plan.R+1)
  let H := horizontalSubgroup A L r
  let B := generators A L r
  let hB : ∀ ⦃g⦄, g ∈ B → g⁻¹ ∈ B := fun {_} h => generators_inv A L r h
  let C' := chartLabels V σ (H : Set G)
  have hσ (v : Γ) : σ v ∈ Q.ambient n := (comp.lift v).property
  have hH : Controlled A (Q.ambient n) (H : Set G) := by
    refine ⟨H,horizontalSubgroup_le L r,horizontalSubgroup_fg L r,{1},finite_singleton _,?_,?_⟩
    · exact singleton_subset_iff.mpr (Q.ambient n).one_mem
    · intro g hg
      exact ⟨g,hg,1,Set.mem_singleton 1,mul_one g⟩
  refine ⟨C',controlled_chartLabels V σ (fun v _ => hσ v) hH,
    2 ^ abelianRank H,Nat.one_le_pow _ _ (by decide),?_⟩
  intro a₀ F S₀ U Pm hFi hSi _ hS₁ hFC hS hU hIn
  obtain ⟨a,ha⟩ := bounded_horizontal_word_radius (A := A) L r (comp.lengthBound plan.R a₀)
  have hStep {x : X} {v : Γ} {g : G} (hx : x ∈ U) (hv : v ∈ V)
      (hv' : v*(π g)⁻¹ ∈ V) (hg : g ∈ F) :
      (wordNear B hB).near a (σ v • x) (σ (v * (π g)⁻¹) • (g • x)) := by
    have hgH := hCH (hFC g hg).1
    rw [hπ g hgH] at hv' ⊢
    obtain ⟨y,hy,hyL,hyEq⟩ := comp.first plan.R a₀ x (hIn x hx).1 (hIn x hx).2.2.2
      ⟨g,hgH⟩ (hFC g hg).1 (hFC g hg).2 v ((mem_ball _ _ _).mp hv) ((mem_ball _ _ _).mp hv')
    exact wordNear_near_iff.mpr ⟨y,ha y hy hyL,hyEq⟩
  have hSecond (x : X) (hx : x ∈ U) (u : Γ) (hu : u ∈ rule.chartMoves) (v : Γ)
      (hv : v ∈ V) (huv : u*v ∈ V) : (wordNear B hB).near a (σ u • (σ v • x)) (σ (u*v) • x) := by
    obtain ⟨y,hy,hyL,hyEq⟩ := comp.second plan.R a₀ x (hIn x hx).1 (hIn x hx).2.2.2
      u v (word_mono (fun _ h => h) (Nat.le_trans (by decide) plan.Rlarge) (isWord_single hu))
      ((mem_ball _ _ _).mp hv) ((mem_ball _ _ _).mp huv)
    exact wordNear_near_iff.mpr ⟨y,ha y hy hyL,hyEq⟩
  let Y := slotImage U V σ
  let S := (stackedTestLabels_finite V σ S₀.finite_toSet).toFinset
  have hY (y : X) (hy : y ∈ Y) : Q.projectedStabilizer m y = Pm := by
    obtain ⟨x,hx,v,_,rfl⟩ := hy
    exact (Q.projectedStabilizer_smul' m x (σ v)).trans (hIn x hx).2.1
  have hYlen (y : X) (hy : y ∈ Y) :
      Q.stabilizerHeight L m y ≤ a₀ + 2*V.sup (L.len ∘ σ) := by
    obtain ⟨x,hx,v,hv,rfl⟩ := hy
    have hLen : L.len (σ v) ≤ V.sup (L.len ∘ σ) := Finset.le_sup (f := L.len ∘ σ) hv
    exact (Q.stabilizerHeight_regular L m x (σ v)).trans <| Nat.add_le_add
      ((Q.stabilizerHeight_le_height L (hn.trans hnm) le_rfl x).trans (hIn x hx).2.2.1)
      (Nat.mul_le_mul_left _ hLen)
  obtain ⟨L₀,hL₀,hRepair⟩ := Q.exists_finite_repair L m Pm S Y _ hY hYlen
  obtain ⟨aux,Z,b,hAux,hSurv,hBound⟩ := cover_cut Q cut L m Pm H
    (horizontalSubgroup_fg L r) (horizontalSubgroup_le L r) B hB
    (fun g hg => Subgroup.subset_closure hg) a U hU V hV σ
    (fun v _ => Q.ambient_mono hnm (hσ v)) S₀ hS₁ hSi hS (fun x hx => (hIn x hx).2.1)
    L₀ (fun _ hg => hL₀ hg) (fun s hs t ht hp => hRepair s ((Set.Finite.mem_toFinset _).mpr hs)
      t ((Set.Finite.mem_toFinset _).mpr ht) hp)
  let U₀ := U \ (⋃ j, (aux j).support)
  have hU₀ : MeasurableSet U₀ := hU.diff (MeasurableSet.iUnion fun j => (aux j).measurable_support)
  have hMaps : MapsTo (CoverSlots.associated σ) (CoverSlots.domain U₀ V) Z := by
    intro x hx
    exact hSurv x.1 hx.1.1 (fun i hi => hx.1.2 (mem_iUnion.mpr ⟨i,hi⟩)) x.2 hx.2
  have hDistinct (x : X) (hx : x ∈ U₀) (u : Γ) (_hu : u ∈ rule.chartMoves) (hu₁ : u ≠ 1)
      (v : Γ) (_hv : v ∈ V) : ¬ moveRel (A : Set G) (σ v • x) (σ u • (σ v • x)) := by
    exact comp.orbit_separated x (hIn x hx.1).1 u v hu₁
  obtain ⟨first,hFirst,hCov⟩ := exists_planned_firstCells A L (Q.height L m) U₀ hU₀ σ F π hFi
    (fun g hg => hπinv g (hFC g hg).1) rule hK₁
    (fun g hg => (hK₀ _).mpr ⟨g,(hFC g hg).1,rfl⟩) comp.slope plan Z a b hMaps
    (fun {_ _ _} hx _ hv hv' hg => hStep hx.1 hv hv' hg) hBound (fun x hx => hSecond x hx.1) hDistinct
  refine ⟨first,aux,fun i => ⟨(hFirst i).1.trans diff_subset,(hFirst i).2⟩,hAux,?_⟩
  intro x hx
  by_cases h : x ∈ ⋃ i, (aux i).support
  · exact Or.inr (mem_iUnion.mp h)
  · exact Or.inl (hCov x ⟨hx,h⟩)

end MetabelianHyperfinite
