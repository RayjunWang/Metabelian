/- Adapted from the checked local Hirsch hyperfiniteness development. -/
import MetabelianProof.PaletteGraph
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false

namespace LocalHirschHyperfinite.FiniteNeighborColoring

variable {X Y : Type*} {d : ℕ}

def follow (edge : Fin d → X → X) : List (Fin d) → X → X
  | [], x => x
  | a :: w, x => follow edge w (edge a x)

theorem follow_append (edge : Fin d → X → X) (a b : List (Fin d)) (x : X) :
    follow edge (a ++ b) x = follow edge b (follow edge a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons i w ih => exact ih (edge i x)

def AgreeOnBall {C : Type*} (edge : Fin d → X → X) (edge' : Fin d → Y → Y)
    (f : X → C) (f' : Y → C) (x : X) (y : Y) (r : ℕ) : Prop :=
  ∀ w : List (Fin d), w.length ≤ r → f (follow edge w x) = f' (follow edge' w y)

theorem AgreeOnBall.center {C : Type*} {edge : Fin d → X → X} {edge' : Fin d → Y → Y}
    {f : X → C} {f' : Y → C} {x : X} {y : Y} {r : ℕ}
    (h : AgreeOnBall edge edge' f f' x y r) : f x = f' y :=
  h [] (Nat.zero_le _)

theorem AgreeOnBall.mono {C : Type*} {edge : Fin d → X → X} {edge' : Fin d → Y → Y}
    {f : X → C} {f' : Y → C} {x : X} {y : Y} {r s : ℕ}
    (h : AgreeOnBall edge edge' f f' x y s) (hrs : r ≤ s) :
    AgreeOnBall edge edge' f f' x y r := fun w hw => h w (hw.trans hrs)

theorem AgreeOnBall.follow {C : Type*} {edge : Fin d → X → X} {edge' : Fin d → Y → Y}
    {f : X → C} {f' : Y → C} {x : X} {y : Y} {r s : ℕ}
    (h : AgreeOnBall edge edge' f f' x y s) (w : List (Fin d))
    (hw : w.length + r ≤ s) :
    AgreeOnBall edge edge' f f' (follow edge w x) (follow edge' w y) r := by
  intro v hv
  rw [← follow_append, ← follow_append]
  exact h (w ++ v) (by simpa using (Nat.add_le_add_left hv _).trans hw)

theorem greedyState_local (edge : Fin d → X → X) (edge' : Fin d → Y → Y)
    (f : X → ℕ) (f' : Y → ℕ) (n : ℕ) (x : X) (y : Y)
    (h : AgreeOnBall edge edge' f f' x y n) :
    greedyState edge f n x = greedyState edge' f' n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [greedyState, h.center]
    split
    · apply congrArg freshColor
      funext i
      apply ih
      exact h.follow [i] (by simp [Nat.add_comm])
    · exact ih _ _ (h.mono (Nat.le_succ _))

theorem greedyColor_local (edge : Fin d → X → X) (edge' : Fin d → Y → Y)
    (f : X → ℕ) (f' : Y → ℕ) (M : ℕ) (x : X) (y : Y)
    (hx : f x < M) (h : AgreeOnBall edge edge' f f' x y M) :
    greedyColor edge f x = greedyColor edge' f' y := by
  unfold greedyColor
  rw [← h.center]
  exact greedyState_local edge edge' f f' (f x+1) x y (h.mono hx)

def binaryWidth (m : ℕ) := Nat.clog 2 m + 1

def bitPalette (d m : ℕ) := (binaryWidth m * 2)^d

private theorem distinguish_bit {m : ℕ} {a b : Fin m} (hn : a ≠ b) :
    ∃ j : Fin (binaryWidth m), a.val.testBit j.val ≠ b.val.testBit j.val := by
  by_contra! he
  apply hn
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < binaryWidth m
  · exact he ⟨j,hj⟩
  · have hM : m ≤ 2^j := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp
      (by unfold binaryWidth at hj; omega)
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le hM),
      Nat.testBit_lt_two_pow (b.isLt.trans_le hM)]

noncomputable def bitPosition {m : ℕ} (a b : Fin m) : Fin (binaryWidth m) := by
  classical
  exact if hn : a ≠ b then (distinguish_bit hn).choose else ⟨0,Nat.succ_pos _⟩

theorem bitPosition_works {m : ℕ} {a b : Fin m} (hn : a ≠ b) :
    a.val.testBit (bitPosition a b).val ≠ b.val.testBit (bitPosition a b).val := by
  classical
  unfold bitPosition
  rw [dif_pos hn]
  exact (distinguish_bit hn).choose_spec

noncomputable def tupleCode (d m : ℕ) :
    (Fin d → Fin (binaryWidth m) × Bool) ≃ Fin (bitPalette d m) :=
  (Fintype.equivFin _).trans (finCongr (by simp [bitPalette,Fintype.card_prod]))

/-- A single recoloring step stores one distinguishing bit and its position per neighbor. -/
noncomputable def bitCompress {m : ℕ} (edge : Fin d → X → X) (q : X → Fin m)
    (x : X) : Fin (bitPalette d m) :=
  tupleCode d m (fun i =>
    let k := bitPosition (q x) (q (edge i x))
    (k,(q x).val.testBit k.val))

theorem bitCompress_proper {m : ℕ} (edge : Fin d → X → X)
    {q : X → Fin m} (h : Proper edge q) : Proper edge (bitCompress edge q) := by
  intro i x he heq
  have htuple := (tupleCode d m).injective heq
  have hi := congrFun htuple i
  have hIdx := congrArg Prod.fst hi
  have hVal := congrArg Prod.snd hi
  have hb := bitPosition_works (h i x he)
  change bitPosition (q x) (q (edge i x)) =
    bitPosition (q (edge i x)) (q (edge i (edge i x))) at hIdx
  change (q x).val.testBit (bitPosition (q x) (q (edge i x))).val =
    (q (edge i x)).val.testBit (bitPosition (q (edge i x)) (q (edge i (edge i x)))).val at hVal
  rw [← hIdx] at hVal
  exact hb hVal

theorem bitCompress_local {m : ℕ} (edge : Fin d → X → X) (edge' : Fin d → Y → Y)
    (q : X → Fin m) (q' : Y → Fin m) (x : X) (y : Y)
    (h : AgreeOnBall edge edge' q q' x y 1) :
    bitCompress edge q x = bitCompress edge' q' y := by
  apply congrArg (tupleCode d m)
  funext i
  have hn := h [i] (by simp)
  change q (edge i x) = q' (edge' i y) at hn
  simp only [h.center,hn]

theorem agree_bitCompress {m r : ℕ} {edge : Fin d → X → X} {edge' : Fin d → Y → Y}
    {q : X → Fin m} {q' : Y → Fin m} {x : X} {y : Y}
    (h : AgreeOnBall edge edge' q q' x y (r+1)) :
    AgreeOnBall edge edge' (bitCompress edge q) (bitCompress edge' q') x y r :=
  fun w hw => bitCompress_local edge edge' q q' _ _
    (h.follow w (Nat.add_le_add_right hw 1))

def compressedRadius (d m : ℕ) := bitPalette d (bitPalette d (bitPalette d m)) + 3

/-- Three bit rounds followed by the finite greedy rule. -/
noncomputable def compress {m : ℕ} (edge : Fin d → X → X) (q : X → Fin m) :
    X → Fin (d+1) :=
  greedyColor edge fun x => (bitCompress edge (bitCompress edge (bitCompress edge q)) x).val

theorem compress_proper {m : ℕ} (edge : Fin d → X → X) (hs : Symmetric edge)
    {q : X → Fin m} (hq : Proper edge q) : Proper edge (compress edge q) := by
  apply greedyColor_proper edge hs
  intro i x hx he
  exact bitCompress_proper _ (bitCompress_proper _ (bitCompress_proper _ hq)) i x hx (Fin.ext he)

theorem compress_local {m : ℕ} (edge : Fin d → X → X) (edge' : Fin d → Y → Y)
    (q : X → Fin m) (q' : Y → Fin m) (x : X) (y : Y)
    (h : AgreeOnBall edge edge' q q' x y (compressedRadius d m)) :
    compress edge q x = compress edge' q' y := by
  let q₃ := bitCompress edge (bitCompress edge (bitCompress edge q))
  let q₃' := bitCompress edge' (bitCompress edge' (bitCompress edge' q'))
  let M := bitPalette d (bitPalette d (bitPalette d m))
  have he : AgreeOnBall edge edge' q₃ q₃' x y M :=
    agree_bitCompress (agree_bitCompress (agree_bitCompress h))
  exact greedyColor_local edge edge' (fun z => (q₃ z).val) (fun z => (q₃' z).val) M x y
    (q₃ x).isLt (fun w hw => congrArg Fin.val (he w hw))

section MeasurableFamilies

variable {A : Type*} [MeasurableSpace A]

theorem bitCompress_measurable_family {m : ℕ} (edge : Fin d → X → X)
    {q : A → X → Fin m} (hq : ∀ x, Measurable (fun a => q a x)) (x : X) :
    Measurable (fun a => bitCompress edge (q a) x) := by
  let f (p : Fin m × Fin m) := (bitPosition p.1 p.2,p.1.val.testBit (bitPosition p.1 p.2).val)
  have hf (i : Fin d) : Measurable (fun a => f (q a x,q a (edge i x))) :=
    (measurable_of_countable f).comp ((hq x).prodMk (hq (edge i x)))
  exact (measurable_of_countable (tupleCode d m)).comp (measurable_pi_lambda _ hf)

theorem greedyColor_measurable_family (edge : Fin d → X → X)
    {q : A → X → ℕ} (hq : ∀ x, Measurable (fun a => q a x)) (x : X) :
    Measurable (fun a => greedyColor edge (q a) x) := by
  classical
  have hs (n : ℕ) (v : X) : Measurable (fun a => greedyState edge (q a) n v) := by
    induction n generalizing v with
    | zero => exact measurable_const
    | succ n ih =>
      have ht : Measurable (fun a i => greedyState edge (q a) n (edge i v)) :=
        measurable_pi_lambda _ (fun i => ih (edge i v))
      exact ((measurable_of_countable freshColor).comp ht).piecewise
        ((hq v) (measurableSet_singleton n)) (ih v)
  have hprod : Measurable (fun p : ℕ × A => greedyState edge (q p.2) (p.1+1) x) :=
    measurable_from_prod_countable_right (fun n => hs (n+1) x)
  exact hprod.comp ((hq x).prodMk measurable_id)

theorem compress_measurable_family {m : ℕ} (edge : Fin d → X → X)
    {q : A → X → Fin m} (hq : ∀ x, Measurable (fun a => q a x)) (x : X) :
    Measurable (fun a => compress edge (q a) x) := by
  apply greedyColor_measurable_family edge _ x
  intro y
  exact (measurable_of_countable Fin.val).comp (bitCompress_measurable_family edge
    (bitCompress_measurable_family edge (bitCompress_measurable_family edge hq)) y)

end MeasurableFamilies

end LocalHirschHyperfinite.FiniteNeighborColoring
