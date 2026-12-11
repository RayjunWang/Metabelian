import HirschProof.ClopenDimension
import HirschProof.LocallyFiniteRadical

set_option autoImplicit false
noncomputable section

open Set Topology TopologicalSpace

namespace LocalHirschHyperfinite

section Translates
variable {G X : Type*} [Group G] [MulAction G X]

/-- The union of translates by a finite collection of group elements. -/
def moveThickening (B : Finset G) (A : Set X) : Set X :=
  {x | ∃ g ∈ B, ∃ z ∈ A, g • z = x}

theorem moveThickening_mono {B : Finset G} {A C : Set X}
    (h : A ⊆ C) : moveThickening B A ⊆ moveThickening B C := by
  rintro x ⟨g,hg,z,hz,rfl⟩
  exact ⟨g,hg,z,h hz,rfl⟩

theorem moveThickening_mono_moves {B C : Finset G} (h : B ⊆ C) (A : Set X) :
    moveThickening B A ⊆ moveThickening C A := by
  rintro x ⟨g,hg,z,hz,rfl⟩
  exact ⟨g,h hg,z,hz,rfl⟩

theorem subset_moveThickening {B : Finset G} (h1 : 1 ∈ B) (A : Set X) :
    A ⊆ moveThickening B A := fun x hx => ⟨1,h1,x,hx,one_smul _ _⟩

theorem isClopen_moveThickening [TopologicalSpace X]
    (hact : ∀ g : G, Continuous (fun x : X => g • x))
    (B : Finset G) {A : Set X} (hA : IsClopen A) :
    IsClopen (moveThickening B A) := by
  have he : moveThickening B A = ⋃ g : (B : Set G), (fun x : X => g.val • x) '' A := by
    ext x
    simp only [moveThickening,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_image]
    exact ⟨fun ⟨g,hg,h⟩ => ⟨⟨g,hg⟩,h⟩,fun ⟨g,h⟩ => ⟨g.val,g.property,h⟩⟩
  rw [he]
  exact isClopen_iUnion_of_finite fun g => isClopen_translate hact g.val hA

def MoveIndependent (B : Finset G) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ g ∈ B, g ≠ 1 → g • x ∉ A

theorem MoveIndependent.mono {B : Finset G} {A C : Set X} (h : MoveIndependent B C)
    (hs : A ⊆ C) : MoveIndependent B A :=
  fun x hx g hg hn he => h x (hs hx) g hg hn (hs he)

private def separatedCenterSet (B : Finset G) : List (Set X) → Set X
  | [] => ∅
  | U::V =>
    let S := separatedCenterSet B V
    S ∪ (U \ moveThickening B S)

private theorem separatedCenterSet_spec [TopologicalSpace X]
    (hact : ∀ g : G, Continuous (fun x : X => g • x))
    {B : Finset G} (hB : SymmetricMoves B) (h1 : 1 ∈ B)
    {L : List (Set X)} (hcl : ∀ U ∈ L, IsClopen U)
    (hsep : ∀ U ∈ L, MoveIndependent B U) :
    IsClopen (separatedCenterSet B L) ∧ MoveIndependent B (separatedCenterSet B L) ∧
      ∀ U ∈ L, U ⊆ moveThickening B (separatedCenterSet B L) := by
  induction L with
  | nil =>
    exact ⟨isClopen_empty,fun _ hx => hx.elim,fun _ h => (List.not_mem_nil h).elim⟩
  | cons U L ih =>
    obtain ⟨hclS,hsepS,hcover⟩ := ih
      (fun A hA => hcl A (List.mem_cons_of_mem U hA))
      (fun A hA => hsep A (List.mem_cons_of_mem U hA))
    let S := separatedCenterSet B L
    let T := U \ moveThickening B S
    change IsClopen (S ∪ T) ∧ MoveIndependent B (S ∪ T) ∧
      ∀ A ∈ U::L, A ⊆ moveThickening B (S ∪ T)
    refine ⟨hclS.union ((hcl U List.mem_cons_self).diff (isClopen_moveThickening hact B hclS)),?_,?_⟩
    · rintro x (hx|hx) g hg hne (hgx|hgx)
      · exact hsepS x hx g hg hne hgx
      · exact hgx.2 ⟨g,hg,x,hx,rfl⟩
      · exact hx.2 ⟨g⁻¹,hB hg,g • x,hgx,inv_smul_smul _ _⟩
      · exact hsep U List.mem_cons_self x hx.1 g hg hne hgx.1
    · intro A hA x hx
      rcases List.mem_cons.mp hA with rfl|hA
      · by_cases he : x ∈ moveThickening B S
        · exact moveThickening_mono subset_union_left he
        · exact subset_moveThickening h1 (S ∪ T) (Or.inr ⟨hx,he⟩)
      · exact moveThickening_mono subset_union_left (hcover _ hA hx)

/-- A finite symmetric neighborhood admits a clopen separated and covering center set. -/
theorem exists_clopen_separated_centers [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (hact : ∀ g : G, Continuous (fun x : X => g • x))
    (hfree : ∀ g : G, ∀ x : X, g • x = x → g = 1)
    (hbasis : IsTopologicalBasis {U : Set X | IsClopen U})
    {B : Finset G} (hB : SymmetricMoves B) (h1 : 1 ∈ B) :
    ∃ S : Set X, IsClopen S ∧ MoveIndependent B S ∧ moveThickening B S = univ := by
  classical
  obtain ⟨n,U,hU,hcover,hind⟩ := exists_clopen_move_separation hact hfree hbasis B
  let L := List.ofFn U
  have hL : ∀ A ∈ L, ∃ i, U i = A := fun A hA => List.mem_ofFn.mp hA
  obtain ⟨hcl,hsep,hcov⟩ := separatedCenterSet_spec hact hB h1
    (fun A hA => by obtain ⟨i,rfl⟩ := hL A hA; exact hU i)
    (fun A hA => by obtain ⟨i,rfl⟩ := hL A hA; exact hind i)
  refine ⟨separatedCenterSet B L,hcl,hsep,Set.eq_univ_of_forall fun x => ?_⟩
  obtain ⟨i,hi⟩ := hcover x
  exact hcov (U i) (List.mem_ofFn.mpr ⟨i,rfl⟩) hi

end Translates

section Coloring

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

def activeMoves (L : Finset G) (A : Set X) (x : X) : Finset G := by
  classical
  exact L.filter fun g => g ≠ 1 ∧ g • x ∈ A

omit [TopologicalSpace X] in
theorem mem_activeMoves {L : Finset G} {A : Set X} {x : X} {g : G} :
    g ∈ activeMoves L A x ↔ g ∈ L ∧ g ≠ 1 ∧ g • x ∈ A := by
  classical
  exact Finset.mem_filter

private structure ClopenMoveColoring (L : Finset G) (k : ℕ) (A : Set X) where
  color : Fin (k+1) → Set X
  clopen : ∀ i, IsClopen (color i)
  inside : ∀ i, color i ⊆ A
  covers : ∀ x ∈ A, ∃ i, x ∈ color i
  independent : ∀ i, MoveIndependent L (color i)
  disjoint : ∀ i j, i ≠ j → Disjoint (color i) (color j)

private def ClopenMoveColoring.empty (L : Finset G) (k : ℕ) :
    ClopenMoveColoring (X := X) L k ∅ where
  color := fun _ => ∅
  clopen := fun _ => isClopen_empty
  inside := fun _ => Set.Subset.rfl
  covers := fun _ h => h.elim
  independent := fun _ _ h => h.elim
  disjoint := fun _ _ _ => Set.disjoint_left.mpr fun _ h => h.elim

open scoped Pointwise in
private theorem ClopenMoveColoring.extend
    (hact : ∀ g : G, Continuous (fun x : X => g • x))
    {L : Finset G} (hL : SymmetricMoves L) {k : ℕ} {A V : Set X}
    (C : ClopenMoveColoring L k A) (hVc : IsClopen V) (hVi : MoveIndependent L V)
    (hdeg : ∀ x ∈ V, (activeMoves L A x).card ≤ k) :
    Nonempty (ClopenMoveColoring L k (A ∪ V)) := by
  classical
  let W (i : Fin (k+1)) : Set X := ⋂ g : {g : (L : Set G) // g.val ≠ 1},
    ((fun x : X => g.val.val • x) ⁻¹' C.color i)ᶜ
  let Cpast (i : Fin (k+1)) := ⋃ j : {j : Fin (k+1) // j < i}, W j.val
  let Vnew : Set X := V \ A
  let Q (i : Fin (k+1)) : Set X := (Vnew ∩ W i) \ Cpast i
  let D (i : Fin (k+1)) : Set X := C.color i ∪ Q i
  have hA : A = ⋃ i, C.color i := by
    ext x
    exact ⟨fun hx => Set.mem_iUnion.mpr (C.covers x hx),fun hx => by
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact C.inside i hi⟩
  have hAc : IsClopen A := hA ▸ isClopen_iUnion_of_finite C.clopen
  have hW (i : Fin (k+1)) {x : X} : x ∈ W i ↔
      ∀ g ∈ L, g ≠ 1 → g • x ∉ C.color i := by
    constructor
    · intro hx g hg hne
      exact Set.mem_iInter.mp hx ⟨⟨g,hg⟩,hne⟩
    · intro hx
      exact Set.mem_iInter.mpr fun g => hx _ g.val.property g.property
  have hWc (i : Fin (k+1)) : IsClopen (W i) := isClopen_iInter_of_finite fun g =>
    ((C.clopen i).preimage (hact g.val.val)).compl
  have hasFresh (x : X) (hx : x ∈ V) : ∃ i : Fin (k+1), x ∈ W i := by
    by_contra! hn
    have used (i : Fin (k+1)) : ∃ g, g ∈ L ∧ g ≠ 1 ∧ g • x ∈ C.color i := by
      simpa only [hW,not_forall,not_not,exists_prop] using hn i
    choose f hfL hfne hfC using used
    let moves := activeMoves L A x
    have hm : Set.MapsTo f (↑(Finset.univ : Finset (Fin (k+1)))) (↑moves : Set G) :=
      fun i _ => mem_activeMoves.mpr ⟨hfL i,hfne i,C.inside i (hfC i)⟩
    have hi : Set.InjOn f (↑(Finset.univ : Finset (Fin (k+1)))) := by
      intro i _ j _ he
      by_contra hne
      exact Set.disjoint_left.mp (C.disjoint i j hne) (hfC i) (he.symm ▸ hfC j)
    have hcard := (Finset.card_le_card_of_injOn f hm hi).trans (hdeg x hx)
    simp at hcard
  refine ⟨⟨D,?_,?_,?_,?_,?_⟩⟩
  · intro i
    exact (C.clopen i).union (((hVc.diff hAc).inter (hWc i)).diff
      (isClopen_iUnion_of_finite fun j => hWc j.val))
  · rintro i x (hx|hx)
    · exact Or.inl (C.inside i hx)
    · exact Or.inr hx.1.1.1
  · intro x hx
    by_cases hxA : x ∈ A
    · obtain ⟨i,hi⟩ := C.covers x hxA
      exact ⟨i,Or.inl hi⟩
    · have hxV : x ∈ V := hx.resolve_left hxA
      let p (m : ℕ) := ∃ i : Fin (k+1), i.val = m ∧ x ∈ W i
      have he : ∃ m, p m := by
        obtain ⟨i,hi⟩ := hasFresh x hxV
        exact ⟨i.val,i,rfl,hi⟩
      obtain ⟨i,hi,hiW⟩ := Nat.find_spec he
      refine ⟨i,Or.inr ⟨⟨⟨hxV,hxA⟩,hiW⟩,?_⟩⟩
      intro hp
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hp
      exact Nat.find_min he (show j.val.val < Nat.find he from hi ▸ j.property) ⟨j.val,rfl,hj⟩
  · rintro i x (hx|hx) g hg hne (hgx|hgx)
    · exact C.independent i x hx g hg hne hgx
    · exact (hW i).mp hgx.1.2 g⁻¹ (hL hg) (inv_ne_one.mpr hne)
        (by simpa only [inv_smul_smul] using hx)
    · exact (hW i).mp hx.1.2 g hg hne hgx
    · exact hVi x hx.1.1.1 g hg hne hgx.1.1.1
  · intro i j hne
    apply Set.disjoint_left.mpr
    rintro x (hxi|hxi) (hxj|hxj)
    · exact Set.disjoint_left.mp (C.disjoint i j hne) hxi hxj
    · exact hxj.1.1.2 (C.inside i hxi)
    · exact hxi.1.1.2 (C.inside j hxj)
    · rcases lt_or_gt_of_ne hne with hij|hji
      · exact hxj.2 (Set.mem_iUnion.mpr ⟨⟨i,hij⟩,hxi.1.2⟩)
      · exact hxi.2 (Set.mem_iUnion.mpr ⟨⟨j,hji⟩,hxj.1.2⟩)

private theorem clopenMoveColoring_on_union
    (hact : ∀ g : G, Continuous (fun x : X => g • x))
    {L : Finset G} (hL : SymmetricMoves L) {k : ℕ} {Y : Set X}
    {l : List (Set X)} (hcl : ∀ U ∈ l, IsClopen U)
    (hsub : ∀ U ∈ l, U ⊆ Y) (hind : ∀ U ∈ l, MoveIndependent L U)
    (hdeg : ∀ x ∈ Y, (activeMoves L Y x).card ≤ k) :
    Nonempty (ClopenMoveColoring L k {x | ∃ A ∈ l, x ∈ A}) := by
  induction l with
  | nil =>
    have he : {x : X | ∃ A ∈ ([] : List (Set X)), x ∈ A} = ∅ := by
      ext x
      simp
    rw [he]
    exact ⟨ClopenMoveColoring.empty L k⟩
  | cons V l ih =>
    let A := {x : X | ∃ U ∈ l, x ∈ U}
    obtain ⟨C⟩ := ih (fun U hu => hcl U (List.mem_cons_of_mem V hu))
      (fun U hu => hsub U (List.mem_cons_of_mem V hu))
      (fun U hu => hind U (List.mem_cons_of_mem V hu))
    have hAY : A ⊆ Y := by
      rintro x ⟨u,hu,hxu⟩
      exact hsub u (List.mem_cons_of_mem V hu) hxu
    have hdeg' (x : X) (hx : x ∈ V) :
        (activeMoves L A x).card ≤ k := by
      have hsub' : activeMoves L A x ⊆ activeMoves L Y x := by
        intro g hg
        obtain ⟨hgL,hne,hgx⟩ := mem_activeMoves.mp hg
        exact mem_activeMoves.mpr ⟨hgL,hne,hAY hgx⟩
      exact (Finset.card_le_card hsub').trans (hdeg x (hsub V List.mem_cons_self hx))
    have he : {x : X | ∃ U ∈ V::l, x ∈ U} = A ∪ V := by
      ext x
      constructor
      · rintro ⟨U,hu,hxu⟩
        rcases List.mem_cons.mp hu with rfl|hu
        · exact Or.inr hxu
        · exact Or.inl ⟨U,hu,hxu⟩
      · rintro (⟨U,hu,hxu⟩|hx)
        · exact ⟨U,List.mem_cons_of_mem V hu,hxu⟩
        · exact ⟨V,List.mem_cons_self,hx⟩
    rw [he]
    exact C.extend hact hL (hcl V List.mem_cons_self) (hind V List.mem_cons_self) hdeg'

/-- A finite set of continuous move maps admits a clopen coloring using one more than
the maximum degree on a clopen subspace. -/
theorem exists_clopen_bounded_degree_coloring [T2Space X] [CompactSpace X]
    (hact : ∀ g : G, Continuous (fun x : X => g • x))
    (hfree : ∀ g : G, ∀ x : X, g • x = x → g = 1)
    (hbasis : IsTopologicalBasis {U : Set X | IsClopen U}) {L : Finset G} (hL : SymmetricMoves L)
    {Y : Set X} (hY : IsClopen Y) {k : ℕ}
    (hdeg : ∀ x ∈ Y, (activeMoves L Y x).card ≤ k) :
    ∃ C : Fin (k+1) → Set X, (∀ i, IsClopen (C i)) ∧ (∀ i, C i ⊆ Y) ∧
      (∀ x ∈ Y, ∃ i, x ∈ C i) ∧ ∀ i, MoveIndependent L (C i) := by
  classical
  obtain ⟨n,U,hUc,hcover,hind⟩ := exists_clopen_move_separation hact hfree hbasis L
  let V (i : Fin n) := U i ∩ Y
  let l := List.ofFn V
  have hLmem : ∀ A ∈ l, ∃ i, V i = A := fun A hA => List.mem_ofFn.mp hA
  have he : {x : X | ∃ A ∈ l, x ∈ A} = Y := by
    ext x
    constructor
    · rintro ⟨A,hA,hx⟩
      obtain ⟨i,rfl⟩ := hLmem A hA
      exact hx.2
    · intro hx
      obtain ⟨i,hi⟩ := hcover x
      exact ⟨V i,List.mem_ofFn.mpr ⟨i,rfl⟩,hi,hx⟩
  have cc := clopenMoveColoring_on_union hact hL
    (fun A hA => by obtain ⟨i,rfl⟩ := hLmem A hA; exact (hUc i).inter hY)
    (fun A hA x hx => by obtain ⟨i,rfl⟩ := hLmem A hA; exact hx.2)
    (fun A hA => by
      obtain ⟨i,rfl⟩ := hLmem A hA
      exact MoveIndependent.mono (hind i) Set.inter_subset_left) hdeg
  rw [he] at cc
  obtain ⟨C⟩ := cc
  exact ⟨C.color,C.clopen,C.inside,C.covers,C.independent⟩

end Coloring

section Packing

open scoped Pointwise
attribute [local instance] Classical.propDecidable

/-- Uniform control of separated configurations in a cubed finite neighborhood. -/
def UniformCubicPacking (G : Type*) [Group G] (k : ℕ) : Prop :=
  ∀ K : Finset G, ∃ B : Finset G, K ⊆ B ∧ 1 ∈ B ∧ SymmetricMoves B ∧
    ∀ T : Finset G, T ⊆ B*B*B →
      (∀ g ∈ T, ∀ h ∈ T, g ≠ h → g*h⁻¹ ∉ B) → T.card ≤ k

universe u

/-- The separated-center construction yields finite dynamic dimension from uniform
cubic packing, with all colors clopen. -/
theorem compactClopenDADLE_of_cubicPacking {G : Type u} [Group G] {k : ℕ}
    (hp : UniformCubicPacking G k) : CompactClopenDADLE G k := by
  classical
  intro X _ _ _ _ hbasis hact hfree K hK
  obtain ⟨B,hKB,h1,hB,hpack⟩ := hp K
  obtain ⟨A,hA,hAi,hAtop⟩ := exists_clopen_separated_centers hact hfree hbasis hB h1
  let L := B*K*B
  have memL (a b c : G) (ha : a ∈ B) (hb : b ∈ K) (hc : c ∈ B) :
      a*b*c ∈ L :=
    Finset.mem_mul.mpr ⟨a*b,Finset.mem_mul.mpr ⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩
  have listL {g : G} (hg : g ∈ L) : ∃ a ∈ B, ∃ b ∈ K, ∃ c ∈ B, a*b*c = g := by
    obtain ⟨d,hd,c,hc,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hd
    exact ⟨a,ha,b,hb,c,hc,rfl⟩
  have hL : SymmetricMoves L := by
    intro g hg
    obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := listL hg
    simpa only [mul_inv_rev,mul_assoc] using memL _ _ _ (hB hc) (hK hb) (hB ha)
  have hdeg (x : X) (_ : x ∈ A) : (activeMoves L A x).card ≤ k := by
    apply hpack
    · intro g hg
      obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := listL (mem_activeMoves.mp hg).1
      exact Finset.mem_mul.mpr ⟨a*b,Finset.mem_mul.mpr ⟨a,ha,b,hKB hb,rfl⟩,c,hc,rfl⟩
    · intro g hg h hh hne hin
      have hgA := (mem_activeMoves.mp hg).2.2
      have hhA := (mem_activeMoves.mp hh).2.2
      have hgh : g*h⁻¹ ≠ 1 := by
        intro he
        apply hne
        simpa using congrArg (fun z : G => z*h) he
      exact hAi (h • x) hhA (g*h⁻¹) hin hgh (by rwa [mul_smul,inv_smul_smul])
  obtain ⟨C,hC,_,hCcover,hCi⟩ := exists_clopen_bounded_degree_coloring hact hfree hbasis hL hA hdeg
  refine ⟨fun i => moveThickening B (C i),fun i => isClopen_moveThickening hact B (hC i),?_,
    B.card,?_⟩
  · intro x
    have hx : x ∈ moveThickening B A := hAtop.symm ▸ Set.mem_univ _
    obtain ⟨g,hg,z,hz,rfl⟩ := hx
    obtain ⟨i,hi⟩ := hCcover z hz
    exact ⟨i,g,hg,z,hi,rfl⟩
  · intro i x
    by_cases hx : x ∈ moveThickening B (C i)
    · obtain ⟨g0,hg0,a,ha,ha0⟩ := hx
      refine ⟨B.image (fun g => g • a),Finset.card_image_le,?_⟩
      intro y hy
      have hc {w : X} (p : Relation.ReflTransGen (TestEdge K (moveThickening B (C i))) x w) :
          ∃ g ∈ B, g • a = w := by
        induction p with
        | refl => exact ⟨g0,hg0,ha0⟩
        | @tail v w p e ih =>
          obtain ⟨g,hg,hgv⟩ := ih
          obtain ⟨j,hj,b,hb,hjw⟩ := e.2.1
          obtain ⟨t,ht,htw⟩ := e.2.2
          have hmove : (j⁻¹*t*g) • a = b := by
            rw [mul_smul,mul_smul,hgv,← mul_smul,mul_smul,htw,← hjw,inv_smul_smul]
          have hIdentity : j⁻¹*t*g = 1 := by
            by_contra hne
            exact hCi i a ha _ (memL _ _ _ (hB hj) ht hg) hne (hmove.symm ▸ hb)
          have hab : a = b := by simpa only [hIdentity,one_smul] using hmove
          exact ⟨j,hj,hab.symm ▸ hjw⟩
      obtain ⟨g,hg,hgy⟩ := hc hy.2
      exact Finset.mem_image.mpr ⟨g,hg,hgy⟩
    · exact ⟨∅,by simp,fun _ h => (hx h.1).elim⟩

/-- Every action of a locally finite group has the one-set finite-component bound. -/
theorem compactClopenDADLE_zero_of_locallyFinite {G : Type u} [Group G]
    (h : IsLocallyFiniteGroup G) : CompactClopenDADLE G 0 := by
  classical
  intro X _ _ _ _ _ _ _ K _
  let H := Subgroup.closure (K : Set G)
  letI : Finite H := h H ⟨K,rfl⟩
  letI := Fintype.ofFinite H
  refine ⟨fun _ => univ,fun _ => isClopen_univ,fun x => ⟨0,Set.mem_univ x⟩,
    Fintype.card H,fun i x => ?_⟩
  refine ⟨Finset.univ.image (fun g : H => (g.val : G) • x),
    Finset.card_image_le.trans (by simp),?_⟩
  intro y hy
  have reach {z : X} (p : Relation.ReflTransGen (TestEdge K univ) x z) :
      ∃ a : H, (a.val : G) • x = z := by
    induction p with
    | refl => exact ⟨1,one_smul _ _⟩
    | @tail v w p e ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨g,hg,hgw⟩ := e.2.2
      let b : H := ⟨g,Subgroup.subset_closure hg⟩
      exact ⟨b*a,by change (g*a.val) • x = w; rw [mul_smul,ha,hgw]⟩
  obtain ⟨a,ha⟩ := reach hy.2
  exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩

end Packing

end LocalHirschHyperfinite
