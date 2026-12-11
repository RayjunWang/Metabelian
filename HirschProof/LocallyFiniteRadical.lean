import Definitions.Def_LocalHirsch20261125
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise

set_option autoImplicit false

namespace LocalHirschHyperfinite
open Set

def IsLocallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Finite H

namespace IsLocallyFiniteGroup

variable {G H : Type*} [Group G] [Group H]

theorem finite_of_fg [Group.FG G] (h : IsLocallyFiniteGroup G) : Finite G := by
  letI : Finite (⊤ : Subgroup G) := h ⊤ Group.FG.out
  exact Finite.of_injective (fun g : G => (⟨g,Subgroup.mem_top g⟩ : (⊤ : Subgroup G)))
    (fun _ _ h' => congrArg Subtype.val h')

theorem fg_map (f : G →* H) (L : Subgroup G) (hL : L.FG) : (L.map f).FG := by
  rcases (Subgroup.fg_iff L).1 hL with ⟨s,rfl,hs⟩
  exact (Subgroup.fg_iff _).2 ⟨f '' s,(f.map_closure s).symm,hs.image _⟩

theorem of_injective (f : G →* H) (hf : Function.Injective f)
    (h : IsLocallyFiniteGroup H) : IsLocallyFiniteGroup G := by
  intro L hL
  letI : Finite (L.map f) := h _ (fg_map f L hL)
  exact Finite.of_injective (L.equivMapOfInjective f hf) (L.equivMapOfInjective f hf).injective

theorem subgroup (h : IsLocallyFiniteGroup G) (L : Subgroup G) :
    IsLocallyFiniteGroup L :=
  of_injective L.subtype L.subtype_injective h

theorem of_surjective (f : G →* H) (hf : Function.Surjective f)
    (h : IsLocallyFiniteGroup G) : IsLocallyFiniteGroup H := by
  classical
  intro L hL
  obtain ⟨s,hs,hsf⟩ := (Subgroup.fg_iff L).mp hL
  let j : H → G := fun x => Classical.choose (hf x)
  have hj (x : H) : f (j x) = x := Classical.choose_spec (hf x)
  let K := Subgroup.closure (j '' s)
  have hK : K.FG := (Subgroup.fg_iff K).2 ⟨_,rfl,hsf.image _⟩
  have himg : f '' (j '' s) = s := by
    ext x
    constructor
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      simpa only [hj] using hz
    · intro hx
      exact ⟨j x,⟨x,hx,rfl⟩,hj x⟩
  have hKL : K.map f = L := by
    change (Subgroup.closure (j '' s)).map f = L
    rw [f.map_closure,himg,hs]
  letI : Finite K := h K hK
  have hKMap : Finite (K.map f) := Finite.of_surjective
    (fun x : K => (⟨f x.val,⟨x.val,x.property,rfl⟩⟩ : K.map f)) (by
      rintro ⟨y,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩)
  exact hKL ▸ hKMap

theorem image (L : Subgroup G) (h : IsLocallyFiniteGroup L) (f : G →* H) :
    IsLocallyFiniteGroup (L.map f) := by
  let φ : L →* L.map f := {
    toFun := fun x => ⟨f x.val,⟨x.val,x.property,rfl⟩⟩
    map_one' := Subtype.ext (map_one f)
    map_mul' := fun _ _ => Subtype.ext (map_mul f _ _) }
  apply of_surjective φ _ h
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

/-- Locally finite groups are closed under extensions. -/
theorem extension (f : G →* H) (hk : IsLocallyFiniteGroup f.ker)
    (hr : IsLocallyFiniteGroup H) : IsLocallyFiniteGroup G := by
  intro L hL
  letI : Group.FG L := (Group.fg_iff_subgroup_fg L).2 hL
  let φ := f.comp L.subtype
  have hRange : φ.range = L.map f := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  letI : Finite φ.range := hRange.symm ▸ hr _ (fg_map f L hL)
  letI : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
  letI : Group.FG φ.ker := φ.ker.fg_of_index_ne_zero
  let ι : φ.ker →* f.ker := {
    toFun := fun g => ⟨g.val.val,g.property⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hι : Function.Injective ι := by
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun v : f.ker => v.val) h))
  exact (φ.finite_iff_finite_ker_range).2 ⟨finite_of_fg (of_injective ι hι hk),inferInstance⟩

theorem of_finite [Finite G] : IsLocallyFiniteGroup G :=
  fun _ _ => inferInstance

theorem sup_normal {L K : Subgroup G} [L.Normal] [K.Normal]
    (hL : IsLocallyFiniteGroup L) (hK : IsLocallyFiniteGroup K) :
    IsLocallyFiniteGroup (L ⊔ K : Subgroup G) := by
  let q : G →* G ⧸ L := QuotientGroup.mk' L
  let f : (L ⊔ K : Subgroup G) →* (L ⊔ K : Subgroup G).map q := {
    toFun := fun x => ⟨q x.val,⟨x.val,x.property,rfl⟩⟩
    map_one' := Subtype.ext (map_one q)
    map_mul' := fun _ _ => Subtype.ext (map_mul q _ _) }
  apply extension f
  · let ι : f.ker →* L := {
      toFun := fun x => ⟨x.val.val, (QuotientGroup.eq_one_iff _).1
        (congrArg Subtype.val x.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    apply of_injective ι _ hL
    intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg (fun v : L => v.val) hxy))
  · have hq : L.map q = ⊥ := (L.map_eq_bot_iff).2 (by
      change L ≤ (QuotientGroup.mk' L).ker
      simp)
    rw [Subgroup.map_sup,hq,bot_sup_eq]
    exact image K hK q

end IsLocallyFiniteGroup

section Radical
variable (G : Type*) [Group G]

def normalLocallyFiniteSubgroups : Set (Subgroup G) :=
  {L | L.Normal ∧ IsLocallyFiniteGroup L}

theorem nonempty_normalLocallyFiniteSubgroups : (normalLocallyFiniteSubgroups G).Nonempty :=
  ⟨⊥,inferInstance,IsLocallyFiniteGroup.of_finite⟩

theorem directed_normalLocallyFiniteSubgroups :
    DirectedOn (· ≤ ·) (normalLocallyFiniteSubgroups G) := by
  rintro L ⟨hLn,hL⟩ K ⟨hKn,hK⟩
  letI := hLn
  letI := hKn
  exact ⟨L ⊔ K,⟨inferInstance,IsLocallyFiniteGroup.sup_normal hL hK⟩,le_sup_left,le_sup_right⟩

def locallyFiniteRadical : Subgroup G := sSup (normalLocallyFiniteSubgroups G)

theorem mem_locallyFiniteRadical {g : G} :
    g ∈ locallyFiniteRadical G ↔ ∃ L ∈ normalLocallyFiniteSubgroups G, g ∈ L :=
  Subgroup.mem_sSup_of_directedOn (nonempty_normalLocallyFiniteSubgroups G)
    (directed_normalLocallyFiniteSubgroups G)

instance locallyFiniteRadical_normal : (locallyFiniteRadical G).Normal := by
  constructor
  intro g hg v
  obtain ⟨L,hL,hgL⟩ := (mem_locallyFiniteRadical G).mp hg
  exact (mem_locallyFiniteRadical G).mpr ⟨L,hL,hL.1.conj_mem g hgL v⟩

theorem le_locallyFiniteRadical {L : Subgroup G} (hn : L.Normal)
    (h : IsLocallyFiniteGroup L) : L ≤ locallyFiniteRadical G :=
  le_sSup ⟨hn,h⟩

theorem locallyFiniteRadical_locallyFinite : IsLocallyFiniteGroup (locallyFiniteRadical G) := by
  classical
  let N := locallyFiniteRadical G
  intro H hH
  obtain ⟨s,rfl⟩ := hH
  have hB : ∃ L ∈ normalLocallyFiniteSubgroups G, ∀ x ∈ s, (x : N).val ∈ L := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨L,hL⟩ := nonempty_normalLocallyFiniteSubgroups G
      exact ⟨L,hL,by simp⟩
    | @insert a t hat ih =>
      obtain ⟨L,hL,hxL⟩ := ih
      obtain ⟨K,hK,haK⟩ := (mem_locallyFiniteRadical G).1 a.property
      obtain ⟨P,hP,hLP,hKP⟩ := directed_normalLocallyFiniteSubgroups G L hL K hK
      refine ⟨P,hP,?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hKP haK
      · exact hLP (hxL x hx)
  obtain ⟨L,hL,hs⟩ := hB
  have hsub : Subgroup.closure (s : Set N) ≤ L.comap N.subtype :=
    (Subgroup.closure_le _).2 (fun x hx => hs x hx)
  let ι : Subgroup.closure (s : Set N) →* L := {
    toFun := fun x => ⟨x.val.val,hsub x.property⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hι : Function.Injective ι := by
    intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg (fun v : L => v.val) hxy))
  letI : Group.FG (Subgroup.closure (s : Set N)) :=
    (Group.fg_iff_subgroup_fg _).2 ⟨s,rfl⟩
  exact IsLocallyFiniteGroup.finite_of_fg (IsLocallyFiniteGroup.of_injective ι hι hL.2)

theorem normal_locallyFinite_in_radical_quotient_eq_bot
    (L : Subgroup (G ⧸ locallyFiniteRadical G)) (hn : L.Normal)
    (hL : IsLocallyFiniteGroup L) : L = ⊥ := by
  let R := locallyFiniteRadical G
  let π : G →* G ⧸ R := QuotientGroup.mk' R
  let K := L.comap π
  let f : K →* L := {
    toFun := fun x => ⟨π x.val,x.property⟩
    map_one' := Subtype.ext (map_one π)
    map_mul' := fun _ _ => Subtype.ext (map_mul π _ _) }
  let ι : f.ker →* R := {
    toFun := fun x => ⟨x.val.val, (QuotientGroup.eq_one_iff _).1
      (congrArg (fun v : L => v.val) x.property)⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hι : Function.Injective ι := by
    intro x y e
    exact Subtype.ext (Subtype.ext (congrArg (fun v : R => v.val) e))
  have hf : IsLocallyFiniteGroup K := IsLocallyFiniteGroup.extension f
    (IsLocallyFiniteGroup.of_injective ι hι (locallyFiniteRadical_locallyFinite G)) hL
  have hKR : K ≤ R := le_locallyFiniteRadical G (hn.comap π) hf
  apply le_antisymm _ bot_le
  intro y hy
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective R y
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff _).2 (hKR hy))

end Radical

theorem map_commutator_derivedSeries {G : Type*} [Group G] (n : ℕ) :
    (derivedSeries (commutator G) n).map (commutator G).subtype = derivedSeries G (n+1) := by
  induction n with
  | zero =>
    rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype, derivedSeries_one]
  | succ n ih =>
    rw [derivedSeries_succ,Subgroup.map_commutator,ih]
    exact (derivedSeries_succ G (n+1)).symm

/-- A solvable torsion group becomes finite when finitely generated. -/
theorem finite_of_fg_torsion_solvable (G : Type*) [Group G] [Group.FG G]
    [Group.IsSolvable G] (hT : Monoid.IsTorsion G) : Finite G := by
  have general (n : ℕ) : ∀ (A : Type _) [Group A] [Group.FG A],
      derivedSeries A n = ⊥ → Monoid.IsTorsion A → Finite A := by
    induction n with
    | zero =>
      intro A _ _ hA _
      haveI : Subsingleton A := ⟨fun u v => by
        have hbot : (⊤ : Subgroup A) = ⊥ := hA
        have h (x : A) : x = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top x)
        rw [h u,h v]⟩
      infer_instance
    | succ n ih =>
      intro A _ _ hA hT'
      let f : A →* Abelianization A := Abelianization.of
      have hfs : Function.Surjective f := QuotientGroup.mk'_surjective (commutator A)
      letI : Group.FG (Abelianization A) := Group.fg_of_surjective hfs
      letI : Finite (Abelianization A) := CommGroup.finite_of_fg_torsion _
        (IsTorsion.of_surjective hfs hT')
      letI : Finite f.range := Finite.of_injective (fun v : f.range => v.val) Subtype.val_injective
      letI : f.ker.FiniteIndex := inferInstance
      letI : Group.FG f.ker := inferInstance
      have hfK : f.ker = commutator A := Abelianization.ker_of A
      letI : Group.FG (commutator A) := hfK ▸ (inferInstance : Group.FG f.ker)
      have hC : derivedSeries (commutator A) n = ⊥ := by
        apply Subgroup.map_subtype_inj.mp
        rw [map_commutator_derivedSeries,Subgroup.map_bot,hA]
      have hfin : Finite (commutator A) := ih _ hC (IsTorsion.subgroup hT' _)
      exact f.finite_iff_finite_ker_range.2 ⟨hfK.symm ▸ hfin,inferInstance⟩
  obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := G)
  exact general n G hn hT

theorem locallyFinite_of_torsion_solvable (G : Type*) [Group G] [Group.IsSolvable G]
    (hT : Monoid.IsTorsion G) : IsLocallyFiniteGroup G := by
  intro H hH
  letI : Group.FG H := (Group.fg_iff_subgroup_fg H).2 hH
  exact finite_of_fg_torsion_solvable H (IsTorsion.subgroup hT H)

theorem normal_torsion_in_radical_quotient_eq_bot (G : Type*) [Group G] [Group.IsSolvable G]
    (H : Subgroup (G ⧸ locallyFiniteRadical G)) (hn : H.Normal)
    (hT : Monoid.IsTorsion H) : H = ⊥ :=
  normal_locallyFinite_in_radical_quotient_eq_bot G H hn (locallyFinite_of_torsion_solvable H hT)

end LocalHirschHyperfinite
