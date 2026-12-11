import MetabelianProof.CoreControl
import MetabelianProof.CoverStatement
import MetabelianProof.RecursiveAnnotated

set_option autoImplicit false

namespace MetabelianHyperfinite.Recursive

open Set
open scoped Pointwise

variable {G X : Type*} [Group G] [Countable G] {A : Subgroup G} [A.Normal]
  [IsMulCommutative (G ⧸ A)]

/-- The finite moves at a level. The level index is one less than the
corresponding positive index of the manuscript. -/
noncomputable def levelMoves (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n : ℕ) : Finset G := by
  classical
  exact ((L.finite_ball (n + 1)).inter_of_left (Q.ambient (n + 1) : Set G)).toFinset

theorem mem_levelMoves (Q : QuotientStages G A) (L : ProperIntegerLength G) (n : ℕ)
    (g : G) : g ∈ levelMoves Q L n ↔ g ∈ L.ball (n + 1) ∧ g ∈ Q.ambient (n + 1) := by
  classical
  exact Set.Finite.mem_toFinset _

theorem one_mem_levelMoves (Q : QuotientStages G A) (L : ProperIntegerLength G) (n : ℕ) :
    1 ∈ levelMoves Q L n :=
  (mem_levelMoves Q L n 1).mpr ⟨by simp [ProperIntegerLength.ball, L.len_one],
    (Q.ambient (n + 1)).one_mem⟩

theorem inv_mem_levelMoves (Q : QuotientStages G A) (L : ProperIntegerLength G) (n : ℕ)
    {g : G} (hg : g ∈ levelMoves Q L n) : g⁻¹ ∈ levelMoves Q L n := by
  obtain ⟨hL, hQ⟩ := (mem_levelMoves Q L n g).mp hg
  refine (mem_levelMoves Q L n g⁻¹).mpr ⟨?_, (Q.ambient (n + 1)).inv_mem hQ⟩
  simpa only [ProperIntegerLength.ball, mem_ofPred_eq, L.len_inv] using hL

theorem levelMoves_mono (Q : QuotientStages G A) (L : ProperIntegerLength G) :
    Monotone (levelMoves Q L) := by
  intro n m h g hg
  obtain ⟨hL, hQ⟩ := (mem_levelMoves Q L n g).mp hg
  change L.len g ≤ n + 1 at hL
  exact (mem_levelMoves Q L m g).mpr ⟨hL.trans (Nat.succ_le_succ h), Q.ambient_mono (Nat.succ_le_succ h) hQ⟩

theorem eventually_mem_levelMoves (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (g : G) : ∃ N, ∀ n, N ≤ n → g ∈ levelMoves Q L n := by
  obtain ⟨k, hk⟩ := Q.ambient_exhaustive g
  refine ⟨max k (L.len g), fun n hn => ?_⟩
  exact (mem_levelMoves Q L n g).mpr ⟨(le_max_right _ _).trans (hn.trans n.le_succ),
    Q.ambient_mono ((le_max_left _ _).trans (hn.trans n.le_succ)) hk⟩

variable [MulAction G X]

noncomputable def levelRel (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n : ℕ) (x y : X) : Prop :=
  moveRel (levelMoves Q L n : Set G) x y

theorem levelRel_refl (Q : QuotientStages G A) (L : ProperIntegerLength G) (n : ℕ) (x : X) :
    levelRel Q L n x x :=
  ⟨1, one_mem_levelMoves Q L n, one_smul _ _⟩

theorem levelRel_symm (Q : QuotientStages G A) (L : ProperIntegerLength G) (n : ℕ)
    {x y : X} (h : levelRel Q L n x y) : levelRel Q L n y x := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, inv_mem_levelMoves Q L n hg, inv_smul_smul _ _⟩

theorem eventually_levelRel (Q : QuotientStages G A) (L : ProperIntegerLength G)
    {x y : X} (h : (MulAction.orbitRel G X).r x y) :
    ∃ N, ∀ n, N ≤ n → levelRel Q L n x y := by
  obtain ⟨g, _, rfl⟩ := (orbitRel_iff_move x y).mp h
  obtain ⟨N, hN⟩ := eventually_mem_levelMoves Q L g
  exact ⟨N, fun n hn => ⟨g, hN n hn, rfl⟩⟩

/-- Coarse label sets known before any numerical length bounds or tests. -/
structure Envelope (Q : QuotientStages G A) (L : ProperIntegerLength G) where
  label : ℕ → Set G
  monotone : Monotone label
  controlled : ∀ n, Controlled A (Q.ambient (n + 1)) (label n)
  moves_subset : ∀ n, (levelMoves Q L n : Set G) ⊆ label n

namespace Envelope

variable {Q : QuotientStages G A} {L : ProperIntegerLength G}

theorem one_mem (E : Envelope Q L) (n : ℕ) : 1 ∈ E.label n :=
  E.moves_subset n (one_mem_levelMoves Q L n)

theorem subset_ambient (E : Envelope Q L) (n : ℕ) : E.label n ⊆ Q.ambient (n + 1) :=
  (E.controlled n).subset_ambient (Q.kernel_le_ambient (n + 1))

noncomputable def initial (Q : QuotientStages G A) (L : ProperIntegerLength G) : Envelope Q L where
  label n := levelMoves Q L n
  monotone := fun _ _ h => Finset.coe_subset.mpr (levelMoves_mono Q L h)
  controlled n := Controlled.of_finite (levelMoves Q L n).finite_toSet
    (fun g hg => ((mem_levelMoves Q L n g).mp hg).2)
  moves_subset _ := Subset.rfl

/-- Propagate the labels of newly assigned rows to every later level. In
particular the next carrier can acquire those rows as new disjoint input classes. -/
def grow (E : Envelope Q L) (n : ℕ) (D : Set G)
    (hD : Controlled A (Q.ambient (n + 1)) D) : Envelope Q L where
  label m := if n ≤ m then E.label m ∪ D else E.label m
  monotone := by
    intro m k h g
    by_cases hnm : n ≤ m
    · have hnk := hnm.trans h
      simp only [if_pos hnm, if_pos hnk, mem_union]
      exact fun hg => hg.elim (fun hm => Or.inl (E.monotone h hm)) Or.inr
    · simp only [if_neg hnm]
      intro hg
      by_cases hnk : n ≤ k
      · simp only [if_pos hnk, mem_union]
        exact Or.inl (E.monotone h hg)
      · simpa only [if_neg hnk] using E.monotone h hg
  controlled m := by
    by_cases hnm : n ≤ m
    · simpa only [if_pos hnm] using
        (E.controlled m).union (hD.mono_ambient (Q.ambient_mono (Nat.succ_le_succ hnm)))
    · simpa only [if_neg hnm] using E.controlled m
  moves_subset m := by
    intro g hg
    by_cases hnm : n ≤ m
    · simp only [if_pos hnm, mem_union]
      exact Or.inl (E.moves_subset m hg)
    · simpa only [if_neg hnm] using E.moves_subset m hg

theorem label_le_grow (E : Envelope Q L) (n : ℕ) (D : Set G)
    (hD : Controlled A (Q.ambient (n + 1)) D) :
    E.label ≤ (E.grow n D hD).label := by
  intro m g hg
  by_cases hnm : n ≤ m <;> simp [grow, hnm, hg]

theorem subset_grow (E : Envelope Q L) (n : ℕ) (D : Set G)
    (hD : Controlled A (Q.ambient (n + 1)) D) : D ⊆ (E.grow n D hD).label n := by
  intro g hg
  simp [grow, hg]

end Envelope

theorem controlled_comp {H : Subgroup G} {C D : Set G}
    (hC : Controlled A H C) (hD : Controlled A H D) : Controlled A H (labelComp C D) :=
  (hD.mul hC).union (hC.mul hD)

theorem controlled_pow {H : Subgroup G} {C : Set G}
    (hC : Controlled A H C) (r : ℕ) : Controlled A H (labelPow C r) := by
  induction r with
  | zero => exact Controlled.of_finite (finite_singleton _) (singleton_subset_iff.mpr H.one_mem)
  | succ r ih => exact controlled_comp ih hC

theorem controlled_wave {H : Subgroup G} {C D : Set G} (hC : Controlled A H C)
    (hD : Controlled A H D) (r : ℕ) : Controlled A H (waveLabels C D r) :=
  controlled_comp (controlled_pow hC r) (controlled_comp hD (controlled_pow hC r))

/-- The possible realizing labels in the record of test sites and ancestors. -/
def extendPath (M T : X → X → Prop) (x y : X) : Prop := x = y ∨ RelComp M T x y

def extendPathLabels (C D : Set G) : Set G := {1} ∪ labelComp C D

theorem extendPath_controlled {H : Subgroup G} {C D : Set G}
    (hC : Controlled A H C) (hD : Controlled A H D) :
    Controlled A H (extendPathLabels C D) :=
  (Controlled.of_finite (finite_singleton _) (singleton_subset_iff.mpr H.one_mem)).union
    (controlled_comp hC hD)

theorem extendPath_bounded (L : ProperIntegerLength G) (h : X → ℕ) (reg : HeightRegular L h)
    {C D : Set G} {M T : X → X → Prop}
    (hM : HasBoundedLabels L h C M) (hT : HasBoundedLabels L h D T) :
    HasBoundedLabels L h (extendPathLabels C D) (extendPath M T) :=
  (boundedLabels_eq L h {1} (mem_singleton _)).union (hM.comp hT reg)

/-- The fixed candidate witness labels. A lift whose projection belongs to the
local stage already belongs to the ambient stage, so the middle ball can be
intersected with that ambient stage before multiplying. -/
def candidateLabels (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n m : ℕ) (C : Set G) : Set G :=
  C⁻¹ * (L.ball (m + 1) ∩ (Q.ambient (m + 1) : Set G)) * C ∩ (Q.ambient (n + 1) : Set G)

theorem candidateLabels_controlled (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n m : ℕ) {C : Set G} (hC : Controlled A (Q.ambient (m + 1)) C) :
    Controlled A (Q.ambient (n + 1)) (candidateLabels Q L n m C) := by
  have hF : Controlled A (Q.ambient (m + 1))
      (L.ball (m + 1) ∩ (Q.ambient (m + 1) : Set G)) :=
    Controlled.of_finite ((L.finite_ball (m + 1)).inter_of_left _) inter_subset_right
  exact ((hC.inv.mul hF).mul hC).inter_ambient (Q.kernel_le_ambient (n + 1))

def candidate (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n m : ℕ) (C : Set G) (b : ℕ → ℕ) : Set X :=
  {x | Q.code (n + 1) (Q.projectedStabilizer (n + 1) x) ≤ m + 1 ∧
    Q.HasWitness L (n + 1) (candidateLabels Q L n m C) x (m + 1 + 2 * b (Q.height L (m + 1) x))}

/-- All levels at most `n` have small lifts at the origin of the test path. -/
def goodOrigin (Q : QuotientStages G A) (L : ProperIntegerLength G) (n m : ℕ) (x : X) : Prop :=
  ∀ k ≤ n, Q.stabilizerHeight L (k + 1) x ≤ m + 1

theorem goodOrigin_mono (Q : QuotientStages G A) (L : ProperIntegerLength G)
    {n k m : ℕ} (hkn : k ≤ n) {x : X} (hx : goodOrigin Q L n m x) :
    goodOrigin Q L k m x := fun i hi => hx i (hi.trans hkn)

theorem eventually_goodOrigin (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n : ℕ) (x : X) : ∃ N, ∀ m, N ≤ m → goodOrigin Q L n m x := by
  let H (k : ℕ) := Q.stabilizerHeight L (k + 1) x
  refine ⟨(Finset.range (n + 1)).sup H, fun m hm k hk => ?_⟩
  exact (Finset.le_sup (f := H) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
    (hm.trans (Nat.le_succ m))

theorem levelRel_bounded (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (E : Envelope Q L) (h : X → ℕ) (n : ℕ) :
    HasBoundedLabels L h (E.label n) (levelRel Q L n) :=
  (boundedLabels_moveRel L h (levelMoves Q L n)
    (fun _ hx => inv_mem_levelMoves Q L n hx)).mono_labels (E.moves_subset n)

theorem witnessLabel_mem_ambient (Q : QuotientStages G A) (n : ℕ) (x : X) {w : List G}
    (hw : w.map (QuotientGroup.mk' A) = Q.generators n (Q.projectedStabilizer n x))
    {g : G} (hg : g ∈ w) : g ∈ Q.ambient n := by
  change QuotientGroup.mk' A g ∈ Q.stage n
  have hp : QuotientGroup.mk' A g ∈ Q.generators n (Q.projectedStabilizer n x) := by
    rw [← hw]
    exact List.mem_map.mpr ⟨g, hg, rfl⟩
  have hc : QuotientGroup.mk' A g ∈ Subgroup.closure
      {q | q ∈ Q.generators n (Q.projectedStabilizer n x)} := Subgroup.subset_closure hp
  rw [Q.generate] at hc
  exact (Q.projectedStabilizer n x).2 hc

theorem mem_candidate_of_origin (Q : QuotientStages G A) (L : ProperIntegerLength G)
    {n m : ℕ} (hnm : n ≤ m) {C : Set G} {b : ℕ → ℕ} {o x : X}
    (ho : goodOrigin Q L n m o)
    {g : G} (hg : g ∈ C) (hgx : g • x = o) (hℓ : L.len g ≤ b (Q.height L (m + 1) x)) :
    x ∈ candidate Q L n m C b := by
  have hgo : g⁻¹ • o = x := by rw [← hgx, inv_smul_smul]
  have hAt := Q.witness_at_stabilizerHeight L (n + 1) o
  have hHeight := ho n le_rfl
  let F := L.ball (m + 1) ∩ (Q.ambient (m + 1) : Set G)
  have hF : Q.HasWitness L (n + 1) F o (m + 1) := by
    obtain ⟨w, hw, hW⟩ := hAt
    refine ⟨w, hw, fun u hu => ?_⟩
    have hLen := (hW u hu).2.2.trans hHeight
    exact ⟨⟨hLen, Q.ambient_mono (Nat.succ_le_succ hnm)
      (witnessLabel_mem_ambient Q (n + 1) o hw hu)⟩, (hW u hu).2.1, hLen⟩
  have hNew := Q.witness_conjugate L (n + 1) F g⁻¹ o hF
  rw [hgo, L.len_inv] at hNew
  refine ⟨?_, ?_⟩
  · rw [← hgo, Q.projectedStabilizer_smul']
    exact (Q.stabilizerHeight_code_le L (n + 1) o).trans hHeight
  · obtain ⟨w, hw, hW⟩ := hNew
    refine ⟨w, hw, fun u hu => ?_⟩
    obtain ⟨huF, huFix, huLen⟩ := hW u hu
    refine ⟨⟨?_, witnessLabel_mem_ambient Q (n + 1) x hw hu⟩, huFix,
      huLen.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hℓ) _)⟩
    obtain ⟨v, hv, rfl⟩ := huF
    rw [inv_inv]
    exact Set.mul_mem_mul (Set.mul_mem_mul (by simpa only [Set.mem_inv, inv_inv] using hg) hv) hg

end MetabelianHyperfinite.Recursive
