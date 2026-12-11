import MetabelianProof.PaletteBox
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace MetabelianHyperfinite.PaletteBox

open PaletteWord
open scoped IsMulCommutative

variable {G : Type*} [Group G] (A : Subgroup G) [IsMulCommutative A]
  (L : ProperIntegerLength G)

abbrev Index (R : ℕ) := ↥(generators A L R)

def letter (R : ℕ) (i : Index A L R) : A :=
  ⟨i.val,((mem_generators A L R i.val).mp i.property).1⟩

/-- The image in the ambient group of an integer coordinate box on the
horizontal generators. The map need not be injective. -/
def ambient (R r : ℕ) : Finset G :=
  (box (letter A L R) r).map ⟨Subtype.val,Subtype.val_injective⟩

theorem mem_ambient {R r : ℕ} {g : G} :
    g ∈ ambient A L R r ↔ ∃ a : A, a ∈ box (letter A L R) r ∧ (a : G) = g :=
  Finset.mem_map

theorem ambient_one (R r : ℕ) : 1 ∈ ambient A L R r :=
  (mem_ambient A L).mpr ⟨1,box_one _ _,rfl⟩

theorem ambient_inv {R r : ℕ} {g : G} (hg : g ∈ ambient A L R r) :
    g⁻¹ ∈ ambient A L R r := by
  obtain ⟨a,ha,rfl⟩ := (mem_ambient A L).mp hg
  exact (mem_ambient A L).mpr ⟨a⁻¹,box_inv _ ha,rfl⟩

theorem ambient_mul {R r s : ℕ} {g h : G} (hg : g ∈ ambient A L R r)
    (hh : h ∈ ambient A L R s) : g*h ∈ ambient A L R (r+s) := by
  obtain ⟨a,ha,rfl⟩ := (mem_ambient A L).mp hg
  obtain ⟨b,hb,rfl⟩ := (mem_ambient A L).mp hh
  exact (mem_ambient A L).mpr ⟨a*b,box_mul _ ha hb,rfl⟩

theorem ambient_mono {R r s : ℕ} (hrs : r ≤ s) :
    ambient A L R r ⊆ ambient A L R s := by
  intro g hg
  obtain ⟨a,ha,hg⟩ := (mem_ambient A L).mp hg
  exact (mem_ambient A L).mpr ⟨a,box_mono _ hrs ha,hg⟩

theorem ambient_mem_subgroup {R r : ℕ} {g : G} (hg : g ∈ ambient A L R r) : g ∈ A := by
  obtain ⟨a,_,rfl⟩ := (mem_ambient A L).mp hg
  exact a.property

theorem ambient_card (R r : ℕ) : (ambient A L R r).card ≤ (2*r+1) ^ (generators A L R).card := by
  rw [ambient, Finset.card_map]
  simpa only [Index,Fintype.card_coe] using box_card (letter A L R) r

theorem word_into_ambient {R r : ℕ} {g : G} (hg : IsWord (generators A L R) r g) :
    g ∈ ambient A L R r := by
  obtain ⟨w,hw,hA,rfl⟩ := hg
  apply ambient_mono A L hw
  clear hw
  induction w with
  | nil => exact ambient_one A L R 0
  | cons a w ih =>
    let i : Index A L R := ⟨a,hA a List.mem_cons_self⟩
    have ha : a ∈ ambient A L R 1 :=
      (mem_ambient A L).mpr ⟨letter A L R i,box_single _ i,rfl⟩
    simpa only [List.prod_cons,List.length_cons, Nat.add_comm 1 w.length] using
      ambient_mul A L ha (ih fun b hb => hA b (List.mem_cons_of_mem a hb))

theorem ambient_generators_mono {R T r : ℕ} (hRT : R ≤ T) {g : G}
    (hg : g ∈ ambient A L R r) : g ∈ ambient A L T r := by
  let e : Index A L R ↪ Index A L T :=
    ⟨fun i => ⟨i.val,generators_mono A L hRT i.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun j : Index A L T => j.val) h)⟩
  obtain ⟨a,ha,rfl⟩ := (mem_ambient A L).mp hg
  exact (mem_ambient A L).mpr ⟨a,box_map e (MonoidHom.id A) (fun i => Subtype.ext rfl) ha,rfl⟩

theorem ambient_conj [A.Normal] {R T r : ℕ} (s : G)
    (hRT : R + 2 * L.len s ≤ T) {g : G} (hg : g ∈ ambient A L R r) :
    s*g*s⁻¹ ∈ ambient A L T r := by
  let e : Index A L R ↪ Index A L T :=
    ⟨fun i => ⟨s*i.val*s⁻¹,generators_mono A L hRT (generators_conj A L R s i.property)⟩,
      fun _ _ h => Subtype.ext ((MulAut.conj s).injective (congrArg Subtype.val h))⟩
  let f : A →* A := (MulAut.conjNormal s).toMonoidHom
  obtain ⟨a,ha,rfl⟩ := (mem_ambient A L).mp hg
  have hfe (i : Index A L R) : letter A L T (e i) = f (letter A L R i) := by
    apply Subtype.ext
    exact (MulAut.conjNormal_apply (H := A) s (letter A L R i)).symm
  exact (mem_ambient A L).mpr ⟨f a,box_map e f hfe ha,MulAut.conjNormal_apply (H := A) s a⟩

private def code (u : ℕ) (z : ℤ) : ℤ :=
  (z + 4*(u : ℤ)) / (2*(u : ℤ)+1)

private theorem code_bounds (u : ℕ) {z : ℤ} (h₁ : -(4*u : ℕ) ≤ z)
    (h₂ : z ≤ (4*u : ℕ)) : 0 ≤ code u z ∧ code u z < 4 := by
  have h₀ : 0 < 2*(u : ℤ)+1 := by omega
  refine ⟨Int.ediv_nonneg (by omega) h₀.le,(Int.ediv_lt_iff_lt_mul h₀).2 (by omega)⟩

private theorem code_eq_diff (u : ℕ) {z w : ℤ} (h : code u z = code u w) :
    -((2*u : ℕ) : ℤ) ≤ z-w ∧ z-w ≤ ((2*u : ℕ) : ℤ) := by
  let a := z + 4*(u : ℤ)
  let b := w + 4*(u : ℤ)
  let m := 2*(u : ℤ)+1
  have hm : 0 < m := by dsimp [m]; omega
  change a / m = b / m at h
  have ha := Int.emod_add_mul_ediv a m
  have hb := Int.emod_add_mul_ediv b m
  rw [h] at ha
  have hab : a - b = a % m - b % m := by omega
  have ha0 := Int.emod_nonneg a hm.ne.symm
  have hb0 := Int.emod_nonneg b hm.ne.symm
  have ha1 := Int.emod_lt_of_pos a hm
  have hb1 := Int.emod_lt_of_pos b hm
  dsimp only [m,a,b] at hab ha0 hb0 ha1 hb1
  omega

variable {X : Type*} [MulAction G X]

/-- Separated points in a fourfold horizontal box inject into independently
chosen integer bins. The proof works on every action, including nonfree ones. -/
theorem card_of_separated (R u : ℕ) (x : X) (D : Finset X)
    (hD : ∀ y ∈ D, moveRel (ambient A L R (4*u) : Set G) x y)
    (hSep : ∀ y ∈ D, ∀ z ∈ D, moveRel (ambient A L R (2*u) : Set G) y z → y = z) :
    D.card ≤ 4 ^ (generators A L R).card := by
  classical
  have hlift (y : D) : ∃ v : Index A L R → ℤ,
      (∀ i, -((4*u : ℕ) : ℤ) ≤ v i ∧ v i ≤ ((4*u : ℕ) : ℤ)) ∧
      ((eval (letter A L R) v : A) : G) • x = y.val := by
    obtain ⟨g,hg,he⟩ := hD y.val y.property
    obtain ⟨a,ha,rfl⟩ := (mem_ambient A L).mp hg
    obtain ⟨v,hv,rfl⟩ := mem_box.mp ha
    exact ⟨v,hv,he⟩
  choose v hv hEq using hlift
  let bin (y : D) (i : Index A L R) : Fin 4 :=
    ⟨(code u (v y i)).toNat, by
      have hc := code_bounds u (hv y i).1 (hv y i).2
      omega⟩
  have hinj : Function.Injective bin := by
    intro y z h
    have hd (i : Index A L R) :
        -((2*u : ℕ) : ℤ) ≤ v z i - v y i ∧ v z i - v y i ≤ ((2*u : ℕ) : ℤ) := by
      have hnat : (code u (v y i)).toNat = (code u (v z i)).toNat :=
        congrArg Fin.val (congrFun h i)
      have h₁ := (code_bounds u (hv y i).1 (hv y i).2).1
      have h₂ := (code_bounds u (hv z i).1 (hv z i).2).1
      have heq : code u (v z i) = code u (v y i) := by omega
      exact code_eq_diff u heq
    apply Subtype.ext
    apply hSep y.val y.property z.val z.property
    let a := eval (letter A L R) (v z - v y)
    have ha : a ∈ box (letter A L R) (2*u) := mem_box.mpr ⟨_,hd,rfl⟩
    refine ⟨a,(mem_ambient A L).mpr ⟨a,ha,rfl⟩,?_⟩
    rw [←hEq y,←mul_smul,←hEq z]
    have he : a * eval (letter A L R) (v y) = eval (letter A L R) (v z) := by
      unfold a
      rw [sub_eq_add_neg, eval_add, eval_neg, inv_mul_cancel_right]
    exact congrArg (fun t : A => (t : G) • x) he
  have hcard := Fintype.card_le_of_injective bin hinj
  simpa only [Index,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using hcard

end MetabelianHyperfinite.PaletteBox
