import HirschProof.ChartExtensions
import HirschProof.ChartRules
import MetabelianProof.PaletteRadius

set_option autoImplicit false
noncomputable section

open scoped Pointwise

namespace LocalHirschHyperfinite.ChartModel

open FiniteNeighborColoring
open MetabelianHyperfinite

variable {G : Type*} [Group G] [Countable G]

def symmetrizeLayer (j : Layer G) : Finset G := by
  classical
  exact j.val ∪ j.val⁻¹

theorem subset_symmetrizeLayer (j : Layer G) : j.val ⊆ symmetrizeLayer j := by
  classical
  exact Finset.subset_union_left

theorem symmetrizeLayer_inv (j : Layer G) (a : G) (ha : a ∈ symmetrizeLayer j) :
    a⁻¹ ∈ symmetrizeLayer j := by
  classical
  simp only [symmetrizeLayer, Finset.mem_union, Finset.mem_inv] at ha ⊢
  rcases ha with ha | ⟨b,hb,hba⟩
  · exact Or.inr ⟨a,ha,rfl⟩
  · exact Or.inl (by rw [← hba, inv_inv]; exact hb)

theorem symmetrizeLayer_card (j : Layer G) : (symmetrizeLayer j).card ≤ 2*j.val.card := by
  classical
  have h := Finset.card_union_le j.val j.val⁻¹
  simpa only [symmetrizeLayer, Finset.card_inv, two_mul] using h

def Raw (p : Layer G → ℕ) := (j : Layer G) → G → Fin (p j)

private theorem symmetrizeLayer_card_le_palette (j : Layer G) :
    (symmetrizeLayer j).card + 1 ≤ max 0 (2*j.val.card) + 1 :=
  Nat.succ_le_succ ((symmetrizeLayer_card j).trans (le_max_right _ _))

def normalized {p : Layer G → ℕ} (q : Raw p) : Patterns (fun _ : Layer G => 0) :=
  fun a => Fin.castLE (symmetrizeLayer_card_le_palette a.1)
    (layerNormalize (symmetrizeLayer a.1) (q a.1) a.2)

def SiteRadius (p : Layer G → ℕ) (j : Layer G) : ℕ :=
  localRadius (symmetrizeLayer j).card (p j)

theorem normalized_agree {p : Layer G → ℕ} (q q' : Raw p) (j : Layer G) (x y : G)
    (h : ∀ t ∈ PaletteWord.ball (symmetrizeLayer j) (SiteRadius p j), q j (t*x) = q' j (t*y)) :
    normalized q (j,x) = normalized q' (j,y) := by
  apply congrArg (Fin.castLE (symmetrizeLayer_card_le_palette j))
  exact layerNormalize_agree _ _ _ _ _ h

variable {K : Finset G} {d : ℕ}

def Rules.activeLayers (r : Rules (fun _ : Layer G => 0) K d) : Finset (Layer G) := by
  classical
  exact r.W.image Prod.fst

theorem Rules.mem_activeLayers (r : Rules (fun _ : Layer G => 0) K d) {j : Layer G} :
    j ∈ r.activeLayers ↔ ∃ x : G, (j,x) ∈ r.W := by
  classical
  simp only [Rules.activeLayers, Finset.mem_image]
  constructor
  · rintro ⟨⟨j',x⟩,hx,rfl⟩
    exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨(j,x),hx,rfl⟩

def Rules.shiftSites (r : Rules (fun _ : Layer G => 0) K d) (T : Finset G) (j : Layer G) :
    Finset G := by
  classical
  exact ((r.W.filter fun a => a.1 = j).image Prod.snd) * T

theorem Rules.mem_shiftSites (r : Rules (fun _ : Layer G => 0) K d)
    {T : Finset G} {j : Layer G} {v : G} :
    v ∈ r.shiftSites T j ↔ ∃ x, (j,x) ∈ r.W ∧ ∃ g ∈ T, x*g = v := by
  classical
  simp only [Rules.shiftSites, Finset.mem_mul, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨_, ⟨⟨_, x⟩, ⟨hx,rfl⟩,rfl⟩, g, hg, rfl⟩
    exact ⟨x,hx,g,hg,rfl⟩
  · rintro ⟨x,hx,g,hg,rfl⟩
    exact ⟨x,⟨(j,x),⟨hx,rfl⟩,rfl⟩,g,hg,rfl⟩

def Rules.readSites (r : Rules (fun _ : Layer G => 0) K d) (p : Layer G → ℕ)
    (T : Finset G) (j : Layer G) : Finset G := by
  classical
  exact PaletteWord.ball (symmetrizeLayer j) (SiteRadius p j) * r.shiftSites T j

/-- A single bounded word chart contains all raw coordinates of the finite
rule under any of the listed right translations. -/
theorem Rules.exists_readSites_radius (r : Rules (fun _ : Layer G => 0) K d)
    (S T : Finset G) (hT : T ⊆ S) (hV : r.V ⊆ S)
    (hW : ∀ a ∈ r.W, a.2 ∈ S) (hLayers : ∀ j ∈ r.activeLayers, symmetrizeLayer j ⊆ S)
    (p : ℕ → Layer G → ℕ) (b : ℕ)
    (hp : ∀ R, ∀ j ∈ r.activeLayers, p R j ≤ PaletteScale.tripleExp (b*(R+1))) :
    ∃ R : ℕ, 2 ≤ R ∧ r.V ⊆ PaletteWord.ball S R ∧
      ∀ j, r.readSites (p R) T j ⊆ PaletteWord.ball S R := by
  classical
  obtain ⟨R,hR⟩ := exists_radius_for_triple_exp S.card b 2
    (fun n => PaletteScale.tripleExp (b*(n+1))) (fun _ => le_rfl)
  have hR2 : 2 ≤ R := by omega
  have oneLetter {v : G} (hv : v ∈ S) : PaletteWord.IsWord S 1 v :=
    ⟨[v], by simp, by simp [hv], by simp⟩
  refine ⟨R,hR2,?_,?_⟩
  · intro v hv
    exact (PaletteWord.mem_ball _ _ _).mpr
      (PaletteWord.word_mono (fun _ h => h) (by omega) (oneLetter (hV hv)))
  · intro j v hv
    obtain ⟨t,ht,x,hx,rfl⟩ := Finset.mem_mul.mp hv
    obtain ⟨w,hw,g,hg,rfl⟩ := r.mem_shiftSites.mp hx
    have hj := r.mem_activeLayers.mpr ⟨w,hw⟩
    have hjs := hLayers j hj
    have hd := Finset.card_le_card hjs
    have hl := localRadius_mono hd (hp R j hj)
    have hm : SiteRadius (p R) j + (1+1) ≤ R := by
      unfold SiteRadius
      omega
    have ht' := PaletteWord.word_mono hjs le_rfl ((PaletteWord.mem_ball _ _ _).mp ht)
    have hw' := oneLetter (hW _ hw)
    have hg' := oneLetter (hT hg)
    exact (PaletteWord.mem_ball _ _ _).mpr
      (PaletteWord.word_mono (fun _ h => h) hm (PaletteWord.word_mul ht' (PaletteWord.word_mul hw' hg')))

theorem Rules.exists_matching_chart (r : Rules (fun _ : Layer G => 0) K d)
    {p : Layer G → ℕ} (T : Finset G) (D : Set G) (q : Raw p)
    (hp : ∀ j ∈ r.activeLayers, (symmetrizeLayer j).card + 1 ≤ p j)
    (hProper : ∀ j ∈ r.activeLayers,
      FiniteNeighborColoring.ProperOn (layerEdge (symmetrizeLayer j)) D (q j))
    (hDomain : ∀ j, (r.readSites p T j : Set G) ⊆ D) :
    ∃ z : Space (fun _ : Layer G => 0), ∀ j v, v ∈ r.shiftSites T j →
      z.val (j,v) = normalized q (j,v) := by
  classical
  apply extend_patterns
  intro j a ha x hx hax
  have ha1 : a ≠ 1 := fun h => j.prop (h ▸ ha)
  obtain ⟨v,hv,_⟩ := r.mem_shiftSites.mp hx
  have hj : j ∈ r.activeLayers := r.mem_activeLayers.mpr ⟨v,hv⟩
  have hc := layerNormalize_proper_on (symmetrizeLayer j) (symmetrizeLayer_inv j) (hp j hj)
    D (q j) (hProper j hj) (subset_symmetrizeLayer j ha) ha1
    (fun t ht => hDomain j (Finset.mem_mul.mpr ⟨t,ht,x,hx,rfl⟩))
    (fun t ht => hDomain j (Finset.mem_mul.mpr ⟨t,ht,a*x,hax,rfl⟩))
  intro h
  apply hc
  apply Fin.ext
  exact (congrArg Fin.val h).symm

/-- A total evaluation of the finite chart rule. Every matching proper chart
determines the same output. -/
def Rules.evaluate (r : Rules (fun _ : Layer G => 0) K d)
    (pattern : (a : ↥r.W) → Palette (fun _ : Layer G => 0) a.val.1) : Fin (d+1) × G := by
  classical
  let P := ∃ z : Space (fun _ : Layer G => 0), ∀ a : ↥r.W, z.val a.val = pattern a
  exact if h : P then (r.color h.choose, r.normalizer h.choose) else (0, 1)

theorem Rules.evaluate_eq (r : Rules (fun _ : Layer G => 0) K d)
    (pattern : (a : ↥r.W) → Palette (fun _ : Layer G => 0) a.val.1)
    (z : Space (fun _ : Layer G => 0)) (hz : ∀ a : ↥r.W, z.val a.val = pattern a) :
    r.evaluate pattern = (r.color z, r.normalizer z) := by
  classical
  unfold Rules.evaluate
  have hP : ∃ q : Space (fun _ : Layer G => 0), ∀ a : ↥r.W, q.val a.val = pattern a := ⟨z,hz⟩
  rw [dif_pos hP]
  obtain ⟨hc, hm⟩ := r.read hP.choose z fun a ha =>
    (hP.choose_spec ⟨a,ha⟩).trans (hz ⟨a,ha⟩).symm
  exact Prod.ext hc hm

def Rules.evaluateRaw (r : Rules (fun _ : Layer G => 0) K d)
    {p : Layer G → ℕ} (q : Raw p) : Fin (d+1) × G :=
  r.evaluate (fun a => normalized q a.val)

theorem Rules.evaluateRaw_measurable {X : Type*} [MeasurableSpace X]
    (r : Rules (fun _ : Layer G => 0) K d) [MeasurableSpace G] [MeasurableSingletonClass G]
    {p : Layer G → ℕ} {q : X → Raw p}
    (hq : ∀ j x, Measurable (fun a => q a j x)) :
    Measurable (fun a => r.evaluateRaw (q a)) := by
  classical
  apply (measurable_of_countable r.evaluate).comp (measurable_pi_lambda _ ?_)
  intro a
  exact (measurable_of_countable (Fin.castLE (symmetrizeLayer_card_le_palette a.val.1))).comp
    (layerNormalize_measurable_family (symmetrizeLayer a.val.1)
      (q := fun y => q y a.val.1) (hq a.val.1) a.val.2)

theorem Rules.evaluateRaw_normalizer_mem (r : Rules (fun _ : Layer G => 0) K d)
    {p : Layer G → ℕ} {T : Finset G} (hT : (1 : G) ∈ T)
    (D : Set G) (q : Raw p)
    (hp : ∀ j ∈ r.activeLayers, (symmetrizeLayer j).card + 1 ≤ p j)
    (hProper : ∀ j ∈ r.activeLayers,
      FiniteNeighborColoring.ProperOn (layerEdge (symmetrizeLayer j)) D (q j))
    (hDomain : ∀ j, (r.readSites p T j : Set G) ⊆ D) :
    (r.evaluateRaw q).2 ∈ r.V := by
  obtain ⟨z, hz⟩ := r.exists_matching_chart T D q hp hProper hDomain
  have he := r.evaluate_eq (fun a => normalized q a.val) z (fun a => by
    apply hz
    exact r.mem_shiftSites.mpr ⟨a.val.2,a.prop,1,hT,mul_one _⟩)
  change (r.evaluate (fun a => normalized q a.val)).2 ∈ r.V
  rw [he]
  exact r.normalizer_mem z

/-- Local chart agreement transfers equality of rule colors to equality of
normalized sites on the two charts. -/
theorem Rules.evaluateRaw_equivariant (r : Rules (fun _ : Layer G => 0) K d)
    {p : Layer G → ℕ} {T : Finset G} (hT : (1 : G) ∈ T)
    (D : Set G) (q q' : Raw p)
    (hp : ∀ j ∈ r.activeLayers, (symmetrizeLayer j).card + 1 ≤ p j)
    (hProper : ∀ j ∈ r.activeLayers,
      FiniteNeighborColoring.ProperOn (layerEdge (symmetrizeLayer j)) D (q j))
    (hDomain : ∀ j, (r.readSites p T j : Set G) ⊆ D)
    {g : G} (hg : g ∈ K) (hgT : g ∈ T)
    (hLink : ∀ (a : Addr G), a ∈ r.W →
      ∀ t ∈ PaletteWord.ball (symmetrizeLayer a.1) (SiteRadius p a.1),
        q a.1 (t*(a.2*g)) = q' a.1 (t*a.2))
    (hColor : (r.evaluateRaw q).1 = (r.evaluateRaw q').1) :
    (r.evaluateRaw q').2 * g = (r.evaluateRaw q).2 := by
  obtain ⟨z, hz⟩ := r.exists_matching_chart T D q hp hProper hDomain
  have he : r.evaluateRaw q = (r.color z, r.normalizer z) :=
    r.evaluate_eq _ z (fun a => by
      apply hz
      exact r.mem_shiftSites.mpr ⟨a.val.2,a.prop,1,hT,mul_one _⟩)
  have he' : r.evaluateRaw q' = (r.color (g • z), r.normalizer (g • z)) :=
    r.evaluate_eq _ (g • z) (fun a => by
      rw [smul_val, hz _ _ (r.mem_shiftSites.mpr ⟨a.val.2,a.prop,g,hgT,rfl⟩)]
      exact normalized_agree q q' a.val.1 (a.val.2*g) a.val.2 (hLink _ a.prop))
  rw [he, he'] at hColor ⊢
  exact r.equivariant z g hg hColor

end LocalHirschHyperfinite.ChartModel
