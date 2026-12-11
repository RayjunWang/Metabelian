import MetabelianProof.CoreStages

set_option autoImplicit false

namespace MetabelianHyperfinite.QuotientStages

open Set

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
variable [MulAction G X] [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X]
variable (Q : QuotientStages G A)

theorem measurableSet_mem_projectedStabilizer (n : ℕ) (q : G ⧸ A) :
    MeasurableSet {x : X | q ∈ (Q.projectedStabilizer n x).val} := by
  classical
  by_cases h : q ∈ Q.stage n
  · have he : {x : X | q ∈ (Q.projectedStabilizer n x).val} =
        ⋃ g : {g : G // QuotientGroup.mk' A g = q}, {x : X | g.val • x = x} := by
      ext x
      change (q ∈ Q.stage n ⊓ (MulAction.stabilizer G x).map (QuotientGroup.mk' A)) ↔ _
      simp only [Subgroup.mem_inf, h, true_and, Subgroup.mem_map,
        MulAction.mem_stabilizer_iff, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨g,hg,hp⟩ => ⟨⟨g,hp⟩,hg⟩, fun ⟨g,hg⟩ => ⟨g.val,hg,g.property⟩⟩
    rw [he]
    exact MeasurableSet.iUnion fun g => measurableSet_eq_fun (measurable_const_smul g.val) measurable_id
  · have he : {x : X | q ∈ (Q.projectedStabilizer n x).val} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => h ((Q.projectedStabilizer n x).property hx)
    rw [he]
    exact MeasurableSet.empty

theorem measurableSet_projectedStabilizer_eq (n : ℕ) (P : {K : Subgroup (G ⧸ A) // K ≤ Q.stage n}) :
    MeasurableSet {x : X | Q.projectedStabilizer n x = P} := by
  classical
  letI : Countable (G ⧸ A) := (QuotientGroup.mk'_surjective A).countable
  have he : {x : X | Q.projectedStabilizer n x = P} =
      ⋂ q : G ⧸ A, {x : X | q ∈ (Q.projectedStabilizer n x).val ↔ q ∈ P.val} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h q => by rw [h], fun h => Subtype.ext (Subgroup.ext h)⟩
  rw [he]
  apply MeasurableSet.iInter
  intro q
  by_cases h : q ∈ P.val
  · simpa only [h, iff_true] using Q.measurableSet_mem_projectedStabilizer (X := X) n q
  · rw [show {x : X | q ∈ (Q.projectedStabilizer n x).val ↔ q ∈ P.val} =
      {x : X | q ∈ (Q.projectedStabilizer n x).val}ᶜ by ext; simp [h]]
    exact (Q.measurableSet_mem_projectedStabilizer (X := X) n q).compl

theorem measurable_code (n : ℕ) :
    Measurable (fun x : X => Q.code n (Q.projectedStabilizer n x)) := by
  classical
  letI : Countable {K : Subgroup (G ⧸ A) // K ≤ Q.stage n} := (Q.injectiveCode n).countable
  apply measurable_to_countable'
  intro b
  change MeasurableSet {x : X | Q.code n (Q.projectedStabilizer n x) = b}
  let StageSubgroup := {K : Subgroup (G ⧸ A) // K ≤ Q.stage n}
  have he : {x : X | Q.code n (Q.projectedStabilizer n x) = b} =
      ⋃ P : {K : StageSubgroup // Q.code n K = b},
        {x : X | Q.projectedStabilizer n x = P.val} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩, fun ⟨P,h⟩ => by rw [h]; exact P.property⟩
  rw [he]
  exact MeasurableSet.iUnion fun P => Q.measurableSet_projectedStabilizer_eq n P.val

/-- The label set is fixed in the group. Only its length bound depends on the point. -/
theorem measurableSet_hasWitness (L : ProperIntegerLength G) (n : ℕ) (W : Set G)
    {b : X → ℕ} (hb : Measurable b) : MeasurableSet {x : X | Q.HasWitness L n W x (b x)} := by
  classical
  letI : Countable {K : Subgroup (G ⧸ A) // K ≤ Q.stage n} := (Q.injectiveCode n).countable
  let Word (P : {K : Subgroup (G ⧸ A) // K ≤ Q.stage n}) :=
    {w : List G // w.map (QuotientGroup.mk' A) = Q.generators n P ∧ ∀ g ∈ w, g ∈ W}
  have he : {x : X | Q.HasWitness L n W x (b x)} =
      ⋃ P, ⋃ w : Word P, {x : X | Q.projectedStabilizer n x = P} ∩
        ⋂ g : {g : G // g ∈ w.val}, {x : X | g.val • x = x ∧ L.len g.val ≤ b x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨w,hw,hW⟩
      exact ⟨_,⟨w,hw,fun g hg => (hW g hg).1⟩,rfl,fun g => (hW g.val g.property).2⟩
    · rintro ⟨P,w,he,hfix⟩
      refine ⟨w.val,by rw [he]; exact w.property.1,?_⟩
      exact fun g hg => ⟨w.property.2 g hg,hfix ⟨g,hg⟩⟩
  rw [he]
  refine MeasurableSet.iUnion fun P => MeasurableSet.iUnion fun w =>
    (Q.measurableSet_projectedStabilizer_eq n P).inter (MeasurableSet.iInter fun g => ?_)
  exact (measurableSet_eq_fun (measurable_const_smul g.val) measurable_id).inter
    (hb (measurableSet_Ici : MeasurableSet (Ici (L.len g.val))))

private theorem measurable_nat_sublevel {f : X → ℕ}
    (h : ∀ n, MeasurableSet {x | f x ≤ n}) : Measurable f := by
  apply measurable_to_countable'
  intro n
  change MeasurableSet {x | f x = n}
  cases n with
  | zero => simpa only [Nat.le_zero] using h 0
  | succ n =>
    rw [show {x | f x = n + 1} = {x | f x ≤ n + 1} \ {x | f x ≤ n} by
      ext x; simp only [mem_ofPred_eq, mem_diff]; omega]
    exact (h _).diff (h _)

variable [IsMulCommutative (G ⧸ A)]

theorem measurable_stabilizerHeight (L : ProperIntegerLength G) (n : ℕ) :
    Measurable (Q.stabilizerHeight L n (X := X)) := by
  apply measurable_nat_sublevel
  intro b
  have he : {x : X | Q.stabilizerHeight L n x ≤ b} =
      {x : X | Q.code n (Q.projectedStabilizer n x) ≤ b} ∩
      {x : X | Q.HasWitness L n Set.univ x b} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro hl
      obtain ⟨w,hw,hL⟩ := Q.witness_at_stabilizerHeight L n x
      exact ⟨(Q.stabilizerHeight_code_le L n x).trans hl,
        w,hw,fun g hg => ⟨(hL g hg).1,(hL g hg).2.1,(hL g hg).2.2.trans hl⟩⟩
    · intro ⟨hc,hw⟩
      exact max_le hc (csInf_le (OrderBot.bddBelow _) hw)
  rw [he]
  exact ((Q.measurable_code n) (measurableSet_Iic : MeasurableSet (Iic b))).inter
    (Q.measurableSet_hasWitness L n Set.univ (measurable_const (a := b)))

theorem measurable_height (L : ProperIntegerLength G) (m : ℕ) :
    Measurable (Q.height L m (X := X)) := by
  apply measurable_nat_sublevel
  intro b
  have he : {x : X | Q.height L m x ≤ b} =
      ⋂ n : (Finset.Icc 1 m : Set ℕ), {x : X | Q.stabilizerHeight L n.val x ≤ b} := by
    ext x
    simp only [height, mem_ofPred_eq, Finset.sup_le_iff, mem_iInter]
    exact ⟨fun h n => h n.val n.property,fun h n hn => h ⟨n,hn⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun n => (Q.measurable_stabilizerHeight L n.val)
    (measurableSet_Iic : MeasurableSet (Iic b))

end MetabelianHyperfinite.QuotientStages
