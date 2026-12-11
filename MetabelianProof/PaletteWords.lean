import Definitions.Def_MetabelianHorizontal
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Set.Card

set_option autoImplicit false
noncomputable section

namespace MetabelianHyperfinite.PaletteWord

open scoped Pointwise

variable {G : Type*} [Group G]

/-- Horizontal letters with a given ambient length bound. -/
def generators (A : Subgroup G) (L : ProperIntegerLength G) (R : ℕ) : Finset G :=
  ((L.finite_ball R).subset (Set.inter_subset_right (t := L.ball R))
    : ((A : Set G) ∩ L.ball R).Finite).toFinset

@[simp] theorem mem_generators (A : Subgroup G) (L : ProperIntegerLength G) (R : ℕ) (g : G) :
    g ∈ generators A L R ↔ g ∈ A ∧ L.len g ≤ R := by
  unfold generators
  exact Set.Finite.mem_toFinset _

theorem generators_one (A : Subgroup G) (L : ProperIntegerLength G) (R : ℕ) :
    1 ∈ generators A L R := by simp [L.len_one]

theorem generators_inv (A : Subgroup G) (L : ProperIntegerLength G) (R : ℕ)
    {g : G} (hg : g ∈ generators A L R) : g⁻¹ ∈ generators A L R := by
  obtain ⟨hgA,hgL⟩ := (mem_generators A L R g).mp hg
  simp [hgA,L.len_inv,hgL]

theorem generators_mono (A : Subgroup G) (L : ProperIntegerLength G) {R T : ℕ}
    (hRT : R ≤ T) : generators A L R ⊆ generators A L T := by
  intro g hg
  simp only [mem_generators] at hg ⊢
  exact ⟨hg.1,hg.2.trans hRT⟩

theorem generators_conj (A : Subgroup G) [A.Normal] (L : ProperIntegerLength G)
    (R : ℕ) (s : G) {g : G} (hg : g ∈ generators A L R) :
    s * g * s⁻¹ ∈ generators A L (R + 2 * L.len s) := by
  obtain ⟨hA,hL⟩ := (mem_generators A L R g).mp hg
  refine (mem_generators A L _ _).mpr ⟨Subgroup.Normal.conj_mem inferInstance _ hA s,?_⟩
  have h₁ := L.len_mul s g
  have h₂ := L.len_mul (s * g) s⁻¹
  rw [L.len_inv] at h₂
  omega

theorem generators_card (A : Subgroup G) (L : ProperIntegerLength G) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ R : ℕ, (generators A L R).card ≤ K ^ (R + 1) := by
  obtain ⟨K,hK,h⟩ := L.exponential_ball
  refine ⟨K,hK,fun R => ?_⟩
  have hsub : (generators A L R : Set G) ⊆ {g : G | L.len g ≤ R} :=
    fun g hg => ((mem_generators A L R g).mp hg).2
  have hle := (Set.encard_mono hsub).trans (h R)
  have hcast : ((generators A L R).card : ℕ∞) ≤ (K : ℕ∞) ^ (R + 1) := by simpa using hle
  exact_mod_cast hcast

/-- A list with letters from a finite generating set and bounded length. -/
def IsWord (B : Finset G) (r : ℕ) (g : G) : Prop :=
  ∃ w : List G, w.length ≤ r ∧ (∀ a ∈ w, a ∈ B) ∧ w.prod = g

/-- Finite ball for products of at most the specified number of letters. -/
def ball (B : Finset G) : ℕ → Finset G
  | 0 => {1}
  | r+1 => by
    classical
    exact insert 1 (B * ball B r)

@[simp] theorem mem_ball (B : Finset G) (r : ℕ) (g : G) :
    g ∈ ball B r ↔ IsWord B r g := by
  classical
  induction r generalizing g with
  | zero =>
    constructor
    · intro hg
      have h : g = 1 := by simpa [ball] using hg
      exact ⟨[],by simp,by simp,h.symm⟩
    · rintro ⟨w,hw,_,rfl⟩
      have hnil : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      simp [hnil,ball]
  | succ r ih =>
    constructor
    · intro hg
      simp only [ball,Finset.mem_insert] at hg
      rcases hg with rfl | hg
      · exact ⟨[],by simp,by simp,rfl⟩
      · obtain ⟨b,hb,d,hd,rfl⟩ := Finset.mem_mul.mp hg
        obtain ⟨w,hw,hB,rfl⟩ := (ih d).mp hd
        exact ⟨b::w, by simpa using Nat.succ_le_succ hw,
          fun z hz => by rcases List.mem_cons.mp hz with rfl|hz; exacts [hb,hB z hz], rfl⟩
    · rintro ⟨w,hw,hB,rfl⟩
      cases w with
      | nil => simp [ball]
      | cons b w =>
        have hw' : w.length ≤ r := Nat.le_of_succ_le_succ hw
        refine Finset.mem_insert_of_mem (Finset.mem_mul.mpr ?_)
        exact ⟨b,hB _ List.mem_cons_self,w.prod,
          (ih _).mpr ⟨w,hw',fun a ha => hB a (List.mem_cons_of_mem b ha),rfl⟩,rfl⟩

theorem word_horizontal (A : Subgroup G) (L : ProperIntegerLength G) (R M : ℕ) (g : G) :
    IsWord (generators A L R) M g ↔ g ∈ horizontalWordBall A L R M := by
  simp only [IsWord,horizontalWordBall,Set.mem_ofPred_eq,mem_generators,ProperIntegerLength.ball]

theorem word_mono {B C : Finset G} {r s : ℕ} {g : G} (hBC : B ⊆ C) (hrs : r ≤ s) :
    IsWord B r g → IsWord C s g :=
  fun ⟨w,hw,hB,he⟩ => ⟨w,hw.trans hrs,fun a ha => hBC (hB a ha),he⟩

theorem word_one (B : Finset G) (r : ℕ) : IsWord B r 1 :=
  ⟨[],Nat.zero_le r,by simp,rfl⟩

theorem word_mul {B : Finset G} {r s : ℕ} {a b : G} :
    IsWord B r a → IsWord B s b → IsWord B (r+s) (a*b) := by
  rintro ⟨u,hu,hB,rfl⟩ ⟨v,hv,hC,rfl⟩
  refine ⟨u++v,by simpa using Nat.add_le_add hu hv,?_,List.prod_append⟩
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · exact hB a ha
  · exact hC a ha

theorem word_inv {B : Finset G} (hB : ∀ ⦃x⦄, x ∈ B → x⁻¹ ∈ B) {n : ℕ} {a : G} :
    IsWord B n a → IsWord B n a⁻¹ := by
  rintro ⟨w,hw,h,rfl⟩
  refine ⟨(w.map Inv.inv).reverse,by simpa using hw,?_,(List.prod_inv_reverse w).symm⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
  exact hB (h x hx)

theorem word_map {H : Type*} [Group H] (f : G →* H) {B : Finset G} {C : Finset H}
    (hf : ∀ g ∈ B, f g ∈ C) {n : ℕ} {a : G} :
    IsWord B n a → IsWord C n (f a) := by
  rintro ⟨w,hw,h,rfl⟩
  refine ⟨w.map f,by simpa using hw,?_,(map_list_prod f w).symm⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact hf _ (h _ hx)

theorem word_mem_subgroup {B : Finset G} (A : Subgroup G) (hA : ∀ x ∈ B, x ∈ A)
    {n : ℕ} {a : G} : IsWord B n a → a ∈ A := by
  rintro ⟨w,_,h,rfl⟩
  exact A.list_prod_mem (fun x hx => hA x (h x hx))

theorem word_conj {A : Subgroup G} [A.Normal] (L : ProperIntegerLength G)
    {R T n : ℕ} (s : G) (hRT : R + 2 * L.len s ≤ T) {a : G} :
    IsWord (generators A L R) n a → IsWord (generators A L T) n (s*a*s⁻¹) := by
  let f := (MulAut.conj s).toMonoidHom
  exact word_map f fun g hg => generators_mono A L hRT (generators_conj A L R s hg)

theorem ball_card (B : Finset G) (n : ℕ) : (ball B n).card ≤ (B.card+1)^n := by
  classical
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball,pow_succ]
    have hmul := Finset.card_mul_le (s := B) (t := ball B n)
    have hi := Finset.card_insert_le (a := 1) (s := B * ball B n)
    have hpos : 1 ≤ (B.card+1)^n := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ B.card * (ball B n).card + 1 := hi.trans (Nat.add_le_add_right hmul 1)
      _ ≤ B.card * ((B.card+1)^n) + (B.card+1)^n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) hpos
      _ = _ := by ring

end MetabelianHyperfinite.PaletteWord
