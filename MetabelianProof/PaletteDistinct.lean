import MetabelianProof.PaletteCompression
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Option

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace LocalHirschHyperfinite.FiniteNeighborColoring

variable {X : Type*} {d m : ℕ}

/-- Distinct colors visible from a vertex, excluding its own color. -/
def seenColors (q : Fin m) (other : Fin d → Fin m) : Finset (Fin m) :=
  (Finset.univ.image other).erase q

def paletteBound (B m : ℕ) : ℕ :=
  (1 + 2 * binaryWidth m)^B

private def feature (a b : Fin m) : Fin (binaryWidth m) × Bool :=
  let i := bitPosition a b
  (i,a.val.testBit i.val)

/-- Sort the distinct colors before filling in the bounded list of features. -/
private def packed (B : ℕ) (a : Fin m) (S : Finset (Fin m)) (i : Fin B) :
    Option (Fin (binaryWidth m) × Bool) :=
  if h : i.val < S.card then
    some (feature a (S.orderEmbOfFin rfl ⟨i.val,h⟩))
  else none

private def packedEquiv (B m : ℕ) :
    (Fin B → Option (Fin (binaryWidth m) × Bool)) ≃ Fin (paletteBound B m) :=
  Fintype.equivFinOfCardEq (by simp [paletteBound,mul_comm,add_comm])

private theorem packed_of_mem (B : ℕ) (a : Fin m) (S : Finset (Fin m)) (hS : S.card ≤ B)
    (b : Fin m) (hb : b ∈ S) : ∃ i, packed B a S i = some (feature a b) := by
  have hr : b ∈ Set.range (S.orderEmbOfFin rfl) := (S.range_orderEmbOfFin rfl).symm ▸ hb
  obtain ⟨i,hi⟩ := hr
  let j : Fin B := ⟨i.val,i.isLt.trans_le hS⟩
  refine ⟨j,?_⟩
  simp only [packed,j,dif_pos i.isLt]
  have hji : (⟨i.val,i.isLt⟩ : Fin S.card) = i := rfl
  rw [hji,hi]

private theorem packed_bit (B : ℕ) (a : Fin m) (S : Finset (Fin m)) (i : Fin B)
    (r : Fin (binaryWidth m) × Bool) (h : packed B a S i = some r) :
    r.2 = a.val.testBit r.1.val := by
  unfold packed at h
  split at h
  · have he := Option.some.inj h
    rw [← he]
    rfl
  · cases h

/-- One Borel recoloring step, with a palette controlled by the number of
distinct neighboring colors at each vertex. -/
def reduceDistinct (B : ℕ) (edge : Fin d → X → X) (q : X → Fin m) (x : X) :
    Fin (paletteBound B m) :=
  packedEquiv B m (packed B (q x) (seenColors (q x) (fun i => q (edge i x))))

theorem reduceDistinct_proper (B : ℕ) (edge : Fin d → X → X) {q : X → Fin m}
    (hProper : Proper edge q)
    (hB : ∀ x, (seenColors (q x) (fun i => q (edge i x))).card ≤ B) :
    Proper edge (reduceDistinct B edge q) := by
  intro i x hi he
  let y := edge i x
  have hn : q x ≠ q y := hProper i x hi
  have hmem : q y ∈ seenColors (q x) (fun j => q (edge j x)) := by
    refine Finset.mem_erase.mpr ⟨hn.symm,?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨j,hj⟩ := packed_of_mem B (q x)
    (seenColors (q x) (fun i => q (edge i x))) (hB x) (q y) hmem
  have h' := congrFun ((packedEquiv B m).injective he) j
  change packed B (q x) _ j = packed B (q y) _ j at h'
  have hbit := packed_bit B (q y) _ j _ (h'.symm.trans hj)
  exact bitPosition_works hn (by simpa only [feature] using hbit)

theorem reduceDistinct_measurable [MeasurableSpace X] (B : ℕ) (edge : Fin d → X → X)
    (he : ∀ i, Measurable (edge i)) {q : X → Fin m} (hq : Measurable q) :
    Measurable (reduceDistinct B edge q) := by
  let f (u : Fin m × (Fin d → Fin m)) :=
    packedEquiv B m (packed B u.1 (seenColors u.1 u.2))
  have hu : Measurable (fun x i => q (edge i x)) :=
    measurable_pi_lambda _ (fun i => hq.comp (he i))
  change Measurable (fun x => f (q x,fun i => q (edge i x)))
  have hf : Measurable f := measurable_of_countable f
  exact hf.comp (hq.prodMk hu)

end LocalHirschHyperfinite.FiniteNeighborColoring
