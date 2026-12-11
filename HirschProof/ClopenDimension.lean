import HirschProof.ChartComponents
import HirschProof.DimensionEquality
import HirschProof.ProperOrbitMetrics

set_option autoImplicit false
noncomputable section

open Set Topology TopologicalSpace

namespace LocalHirschHyperfinite

section FiniteTests

variable {G X : Type*} [Group G] [MulAction G X]

theorem testComponent_mono {K L : Finset G} (hKL : K ⊆ L) {A B : Set X} (hAB : A ⊆ B)
    {x y : X} (h : TestComponent K A x y) : TestComponent L B x y := by
  have hEdge : TestEdge K A ≤ TestEdge L B := by
    rintro u v ⟨hu,hv,g,hg,he⟩
    exact ⟨hAB hu,hAB hv,g,hKL hg,he⟩
  exact ⟨hAB h.1,Relation.ReflTransGen.mono hEdge x y h.2⟩

theorem testComponent_end {K : Finset G} {A : Set X} {x y : X}
    (h : TestComponent K A x y) : y ∈ A := by
  obtain ⟨hx,p⟩ := h
  cases p with
  | refl => exact hx
  | tail _ he => exact he.2.1

theorem testComponent_symm {K : Finset G} (hK : SymmetricMoves K)
    {A : Set X} {x y : X} (h : TestComponent K A x y) : TestComponent K A y x := by
  refine ⟨testComponent_end h,?_⟩
  have he : Symmetric (TestEdge K A) := by
    rintro u v ⟨hu,hv,g,hg,rfl⟩
    exact ⟨hv,hu,g⁻¹,hK hg,inv_smul_smul _ _⟩
  have rev {u v : X} (p : Relation.ReflTransGen (TestEdge K A) u v) :
      Relation.ReflTransGen (TestEdge K A) v u := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact (Relation.ReflTransGen.single (he e)).trans ih
  exact rev h.2

theorem testComponent_trans {K : Finset G} {A : Set X} {x y z : X}
    (h : TestComponent K A x y) (h' : TestComponent K A y z) :
    TestComponent K A x z := ⟨h.1,h.2.trans h'.2⟩

theorem free_smul_injective
    (hfree : ∀ g : G, ∀ x : X, g • x = x → g = 1) (x : X) :
    Function.Injective (fun g : G => g • x) := by
  intro g h he
  change g • x = h • x at he
  have hg := hfree (h⁻¹*g) x (by rw [mul_smul,he,inv_smul_smul])
  simpa using congrArg (fun a : G => h*a) hg

section Topology
variable [TopologicalSpace X]
variable (hact : ∀ g : G, Continuous (fun x : X => g • x))
variable (hfree : ∀ g : G, ∀ x : X, g • x = x → g = 1)

include hact in
theorem isClopen_translate (g : G) {A : Set X} (hA : IsClopen A) :
    IsClopen ((fun x : X => g • x) '' A) := by
  have he : (fun x : X => g • x) '' A = (fun x : X => g⁻¹ • x) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,inv_smul_smul] using hy
    · intro hx
      exact ⟨g⁻¹ • x,hx,smul_inv_smul _ _⟩
  rw [he]
  exact hA.preimage (hact _)

include hact hfree in
/-- A bounded component is determined by the membership pattern of its finite displacement set. -/
theorem isClopen_testComponent {K V : Finset G} {A : Set X} (hA : IsClopen A)
    (hV : ∀ x y, TestComponent K A x y → ∃ g ∈ V, g • x = y)
    (g : G) : IsClopen {x | TestComponent K A x (g • x)} := by
  classical
  let I := ({1} ∪ V : Finset G)
  let C (x : X) : Set X := ⋂ t : (I : Set G),
    if t.val • x ∈ A then (fun y : X => t.val • y) ⁻¹' A
    else ((fun y : X => t.val • y) ⁻¹' A)ᶜ
  have hC (x : X) : IsClopen (C x) := by
    apply isClopen_iInter_of_finite
    intro t
    split
    · exact hA.preimage (hact _)
    · exact (hA.preimage (hact _)).compl
  have hxC (x : X) : x ∈ C x := by
    apply Set.mem_iInter.mpr
    intro t
    by_cases ht : t.val • x ∈ A <;> simp [ht]
  have agree {x y : X} (h : y ∈ C x) (t : G) (ht : t ∈ I) : t • x ∈ A ↔ t • y ∈ A := by
    have hh := Set.mem_iInter.mp h ⟨t,ht⟩
    by_cases htx : t • x ∈ A <;> simp_all
  have move {x y : X} (h : y ∈ C x) :
      TestComponent K A x (g • x) ↔ TestComponent K A y (g • y) := by
    suffices aux : ∀ (u v : X),
        (∀ t ∈ I, t • u ∈ A ↔ t • v ∈ A) →
        TestComponent K A u (g • u) → TestComponent K A v (g • v) by
      exact ⟨aux x y (agree h),aux y x (fun t ht => (agree h t ht).symm)⟩
    intro u v hp hu
    have hv : v ∈ A := by
      have h1 := hp 1 (by simp [I])
      simpa only [one_smul] using h1.mp (by simpa only [one_smul] using hu.1)
    refine ⟨hv,?_⟩
    have tr {w : X} (p : Relation.ReflTransGen (TestEdge K A) u w) :
        ∀ a : G, a • u = w → Relation.ReflTransGen (TestEdge K A) v (a • v) := by
      induction p with
      | refl =>
        intro a ha
        rw [hfree a u ha,one_smul]
      | @tail z w p e ih =>
        intro b hb
        obtain ⟨a,ha,haz⟩ := hV _ _ ⟨hu.1,p⟩
        obtain ⟨t,ht,hte⟩ := e.2.2
        have hbV : b ∈ V := by
          obtain ⟨j,hj,hje⟩ := hV _ _ ⟨hu.1,p.tail e⟩
          exact (free_smul_injective hfree u (hje.trans hb.symm)) ▸ hj
        have hba : t*a = b := free_smul_injective hfree u (by
          change (t*a) • u = b • u
          rw [mul_smul,haz,hte,hb])
        apply (ih a haz).tail
        refine ⟨(hp a (Finset.mem_union_right _ ha)).mp (haz ▸ e.1),
          (hp b (Finset.mem_union_right _ hbV)).mp (hb ▸ e.2.1),t,ht,?_⟩
        rw [← mul_smul,hba]
    exact tr hu.2 g rfl
  constructor
  · rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact Filter.mem_of_superset ((hC x).2.mem_nhds (hxC x)) (fun y hy => fun h =>
      hx ((move hy).mpr h))
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact Filter.mem_of_superset ((hC x).2.mem_nhds (hxC x)) (fun y hy => (move hy).mp hx)

variable [T2Space X] [CompactSpace X]

include hact hfree in
/-- A finite clopen cover separates every point from its translates by a finite set of
nonidentity moves. -/
theorem exists_clopen_move_separation
    (hbasis : IsTopologicalBasis {U : Set X | IsClopen U}) (V : Finset G) :
    ∃ n : ℕ, ∃ U : Fin n → Set X, (∀ i, IsClopen (U i)) ∧
      (∀ x, ∃ i, x ∈ U i) ∧
      ∀ i x, x ∈ U i → ∀ g ∈ V, g ≠ 1 → g • x ∉ U i := by
  classical
  have localCover (x : X) : ∃ U : Set X, IsClopen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ g ∈ V, g ≠ 1 → g • y ∉ U := by
    have oneMove (g : {g : (V : Set G) // g.val ≠ 1}) :
        ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ ∀ y ∈ U, (g.val.val : G) • y ∉ U := by
      have hne : x ≠ (g.val.val : G) • x := fun h => g.property (hfree _ _ h.symm)
      obtain ⟨A,B,hA,hB,hxA,hxB,hd⟩ := t2_separation hne
      have hxAB : x ∈ A ∩ (fun y : X => (g.val.val : G) • y) ⁻¹' B := ⟨hxA,hxB⟩
      obtain ⟨U,hU,hxU,hu⟩ :=
        hbasis.exists_subset_of_mem_open hxAB (hA.inter (hB.preimage (hact _)))
      exact ⟨U,hU,hxU,fun y hy hgy => Set.disjoint_left.mp hd (hu hgy).1 (hu hy).2⟩
    choose T hT hxT ht using oneMove
    refine ⟨⋂ g, T g,isClopen_iInter_of_finite hT,Set.mem_iInter.mpr hxT,?_⟩
    intro y hy g hg hne hgy
    exact ht ⟨⟨g,hg⟩,hne⟩ y (Set.mem_iInter.mp hy _) (Set.mem_iInter.mp hgy _)
  choose U hU hxU ht using localCover
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun x => (hU x).2)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hxU x⟩)
  let e := s.equivFin
  refine ⟨s.card,fun i => U (e.symm i).val,fun i => hU _,fun x => ?_,?_⟩
  · obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨e ⟨y,hy⟩,by simpa using hxy⟩
  · intro i
    exact ht _


include hact hfree in
/-- Bounded clopen components have a clopen transversal. -/
theorem exists_clopen_component_transversal
    (hbasis : IsTopologicalBasis {U : Set X | IsClopen U})
    {K V : Finset G} (hK : SymmetricMoves K) {A : Set X} (hA : IsClopen A)
    (hV : ∀ x y, TestComponent K A x y → ∃ g ∈ V, g • x = y) :
    ∃ S : Set X, IsClopen S ∧ S ⊆ A ∧ ∀ x ∈ A, ∃! y, y ∈ S ∧ TestComponent K A x y := by
  classical
  obtain ⟨n,C,hC,hcov,hsep⟩ := exists_clopen_move_separation hact hfree hbasis V
  let L (i : Fin n) := ⋃ j : {j : Fin n // j < i}, C j.val
  let T (i : Fin n) := (A ∩ C i) ∩
    ⋂ g : (V : Set G), ({x | TestComponent K A x (g.val • x)} ∩
      (fun x : X => g.val • x) ⁻¹' L i)ᶜ
  let S := ⋃ i, T i
  have hL (i : Fin n) : IsClopen (L i) := isClopen_iUnion_of_finite fun j => hC j.val
  have hm {x : X} : x ∈ S ↔ x ∈ A ∧ ∃ i, x ∈ C i ∧
      ∀ y, TestComponent K A x y → ∀ j < i, y ∉ C j := by
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      refine ⟨hi.1.1,i,hi.1.2,?_⟩
      intro y hy j hj hyj
      obtain ⟨g,hg,rfl⟩ := hV _ _ hy
      exact Set.mem_iInter.mp hi.2 ⟨g,hg⟩ ⟨hy,Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hyj⟩⟩
    · rintro ⟨hx,i,hi,h⟩
      refine Set.mem_iUnion.mpr ⟨i,⟨hx,hi⟩,Set.mem_iInter.mpr ?_⟩
      rintro g ⟨hg,hl⟩
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hl
      exact h _ hg _ j.property hj
  refine ⟨S,?_,fun x hx => (hm.mp hx).1,?_⟩
  · exact isClopen_iUnion_of_finite fun i => (hA.inter (hC i)).inter
      (isClopen_iInter_of_finite fun g =>
        ((isClopen_testComponent hact hfree hA hV g.val).inter
          ((hL i).preimage (hact _))).compl)
  · intro x hx
    let p (m : ℕ) := ∃ (i : Fin n) (y : X), i.val = m ∧ TestComponent K A x y ∧ y ∈ C i
    have he : ∃ m, p m := by
      obtain ⟨i,hi⟩ := hcov x
      exact ⟨i.val,i,x,rfl,⟨hx,.refl⟩,hi⟩
    obtain ⟨i,y,hmin,hxy,hyi⟩ := Nat.find_spec he
    have hsmall : ∀ z, TestComponent K A y z → ∀ j < i, z ∉ C j := by
      intro z hyz j hj hz
      exact Nat.find_min he (show j.val < Nat.find he from hmin ▸ hj)
        ⟨j,z,rfl,testComponent_trans hxy hyz,hz⟩
    refine ⟨y,⟨hm.mpr ⟨testComponent_end hxy,i,hyi,hsmall⟩,hxy⟩,?_⟩
    rintro z ⟨hzS,hxz⟩
    obtain ⟨_,j,hzj,hj⟩ := hm.mp hzS
    have hyz := testComponent_trans (testComponent_symm hK hxy) hxz
    have hzy := testComponent_symm hK hyz
    have hij : i = j := le_antisymm (le_of_not_gt (fun hlt => hsmall z hyz j hlt hzj))
      (le_of_not_gt (fun hlt => hj y hzy i hlt hyi))
    subst j
    obtain ⟨g,hg,hgz⟩ := hV y z hyz
    have h1 : g = 1 := by
      by_contra hn
      exact hsep i y hyi g hg hn (hgz ▸ hzj)
    simpa only [h1,one_smul] using hgz.symm

end Topology
end FiniteTests

section OrbitCovers

variable {G X : Type*} [Group G] [MulAction G X]

/-- The ordinary finite-cover definition for the left translation action of the group. -/
def OrdinaryGroupAsdimLE (B : ProperGroupBalls G) (d : ℕ) : Prop :=
  ∀ r : ℕ, ∃ U : Fin (d+1) → Set G, ∃ R : ℕ,
    (∀ g, ∃ i, g ∈ U i) ∧ ∀ i g h, TestComponent (B.ball r) (U i) g h →
      ∃ k ∈ B.ball R, k*g = h

variable [TopologicalSpace X]

/-- A finite clopen cover whose components are bounded in a specified orbit metric. -/
def ClopenBallCover (B : ProperGroupBalls G) (d r R : ℕ) (A : Set X) : Prop :=
  ∃ U : Fin (d+1) → Set X, (∀ i, IsClopen (U i)) ∧ (∀ i, U i ⊆ A) ∧
    (∀ x ∈ A, ∃ i, x ∈ U i) ∧ ∀ i x y, TestComponent (B.ball r) (U i) x y →
      ∃ g ∈ B.ball R, g • x = y

variable [T2Space X] [CompactSpace X]

/-- On a clopen set of bounded components, a clopen transversal makes an ordinary
group cover usable with the same number of colors. -/
theorem clopen_cover_on_bounded_components (B : ProperGroupBalls G)
    (hact : ∀ g : G, Continuous (fun x : X => g • x))
    (hfree : ∀ g : G, ∀ x : X, g • x = x → g = 1)
    (hbasis : IsTopologicalBasis {U : Set X | IsClopen U})
    {A : Set X} (hA : IsClopen A) {s t r R d : ℕ} (hrs : r ≤ s)
    (hAcomp : ∀ x y, TestComponent (B.ball s) A x y → ∃ g ∈ B.ball t, g • x = y)
    (U : Fin (d+1) → Set G) (hU : ∀ g, ∃ i, g ∈ U i)
    (hUR : ∀ i g h, TestComponent (B.ball r) (U i) g h → ∃ k ∈ B.ball R, k*g = h) :
    ClopenBallCover B d r R A := by
  classical
  let K := B.ball s
  have hK : SymmetricMoves K := fun _ h => B.inv_mem h
  obtain ⟨S,hS,hSA,hSuni⟩ := exists_clopen_component_transversal hact hfree hbasis hK hA hAcomp
  let Q (g : G) : Set X := {x | TestComponent K A x (g • x)}
  let V (i : Fin (d+1)) : Set X := ⋃ g : {g : (B.ball t : Set G) // g.val ∈ U i},
    (fun x : X => g.val.val • x) '' (S ∩ Q g.val.val)
  have hV (i : Fin (d+1)) {x : X} : x ∈ V i ↔ ∃ g ∈ B.ball t, g ∈ U i ∧
      ∃ a ∈ S, TestComponent K A a (g • a) ∧ g • a = x := by
    constructor
    · intro hx
      obtain ⟨g,a,ha,he⟩ := Set.mem_iUnion.mp hx
      exact ⟨g.val.val,g.val.property,g.property,a,ha.1,ha.2,he⟩
    · rintro ⟨g,hg,hgi,a,ha,haq,hax⟩
      exact Set.mem_iUnion.mpr ⟨⟨⟨g,hg⟩,hgi⟩,a,⟨ha,haq⟩,hax⟩
  have hVA (i : Fin (d+1)) : V i ⊆ A := by
    intro x hx
    obtain ⟨g,_,_,a,_,hac,rfl⟩ := (hV i).mp hx
    exact testComponent_end hac
  refine ⟨V,fun i => isClopen_iUnion_of_finite (fun g =>
    isClopen_translate hact g.val.val (hS.inter (isClopen_testComponent hact hfree hA hAcomp _))),
    hVA,?_,?_⟩
  · intro x hx
    obtain ⟨a,⟨ha,hxa⟩,_⟩ := hSuni x hx
    have hax := testComponent_symm hK hxa
    obtain ⟨g,hg,hgx⟩ := hAcomp _ _ hax
    obtain ⟨i,hi⟩ := hU g
    exact ⟨i,(hV i).mpr ⟨g,hg,hi,a,ha,hgx.symm ▸ hax,hgx⟩⟩
  · intro i x y hxy
    have hs (w : X) (h : TestComponent (B.ball r) (V i) x w) : TestComponent K A x w :=
      testComponent_mono (B.mono hrs) (hVA i) h
    obtain ⟨a,_,huni⟩ := hSuni x (hVA i hxy.1)
    have hc (w : X) (hw : TestComponent (B.ball r) (V i) x w) :
        ∃ g ∈ U i, g • a = w := by
      obtain ⟨g,_,hgi,b,hb,hbw,hgb⟩ := (hV i).mp (testComponent_end hw)
      have hwb : TestComponent K A w b := testComponent_symm hK (hgb ▸ hbw)
      have hba := huni b ⟨hb,testComponent_trans (hs w hw) hwb⟩
      exact ⟨g,hgi,by simpa only [hba] using hgb⟩
    obtain ⟨g,hgi,hgx⟩ := hc x ⟨hxy.1,.refl⟩
    obtain ⟨l,hli,hly⟩ := hc y hxy
    have geodesic {w : X} (p : Relation.ReflTransGen (TestEdge (B.ball r) (V i)) x w) :
        ∀ j : G, j • a = w → Relation.ReflTransGen (TestEdge (B.ball r) (U i)) g j := by
      induction p with
      | refl =>
        intro j hj
        have hgj := free_smul_injective hfree a (hgx.trans hj.symm)
        rw [← hgj]
      | @tail w z p e ih =>
        intro j hj
        obtain ⟨k,hki,hkw⟩ := hc w ⟨hxy.1,p⟩
        obtain ⟨l,hli',hlz⟩ := hc z ⟨hxy.1,p.tail e⟩
        obtain ⟨t,ht,htz⟩ := e.2.2
        have hjl := free_smul_injective hfree a (hj.trans hlz.symm)
        have htk := free_smul_injective hfree a (show (t*k) • a = j • a by
          rw [mul_smul,hkw,htz,hj])
        exact (ih k hkw).tail ⟨hki,hjl.symm ▸ hli',t,ht,htk⟩
    obtain ⟨k,hk,hkl⟩ := hUR i g l ⟨hgi,geodesic hxy.2 l hly⟩
    exact ⟨k,hk,by rw [← hgx,← mul_smul,hkl,hly]⟩

end OrbitCovers

section Sharpening
variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
variable [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable (B : ProperGroupBalls G)

omit [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] in
private theorem orbitBall_component_iff [MeasurableSpace X] [MeasurableEq X]
    (hact : BorelAction G X) (r : ℕ) (A : Set X) (x y : X) :
    (B.toBorelNear hact).comp r A x y ↔ TestComponent (B.ball r) A x y := Iff.rfl

omit [Countable G] [T2Space X] [SecondCountableTopology X] in
private theorem clopenBallCover_empty (d r R : ℕ) : ClopenBallCover B d r R (∅ : Set X) :=
  ⟨fun _ => ∅,fun _ => isClopen_empty,fun _ => Subset.rfl,fun _ h => h.elim,
    fun _ _ _ h => h.1.elim⟩

private theorem clopenBallCover_union (hact : ∀ g : G, Continuous (fun x : X => g • x))
    {d r a b : ℕ} {A C : Set X}
    (hA : ClopenBallCover B d r a A) (hC : ClopenBallCover B d (r+a+r) b C) :
    ClopenBallCover B d r (2*(b+r+a)) (A ∪ C) := by
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  have hm : BorelAction G X := fun g => (hact g).measurable
  obtain ⟨U,hU,hUA,hAU,hUb⟩ := hA
  obtain ⟨V,hV,hVC,hCV,hVb⟩ := hC
  refine ⟨fun i => U i ∪ V i,fun i => (hU i).union (hV i),
    fun i => union_subset_union (hUA i) (hVC i),?_,?_⟩
  · rintro x (hx|hx)
    · obtain ⟨i,hi⟩ := hAU x hx
      exact ⟨i,Or.inl hi⟩
    · obtain ⟨i,hi⟩ := hCV x hx
      exact ⟨i,Or.inr hi⟩
  · intro i x y hxy
    let D := B.toBorelNear hm
    have hUb' : D.boundComp (U i) r a := fun {u v} h =>
      hUb i u v ((orbitBall_component_iff B hm r (U i) u v).mp h)
    have hVb' : D.boundComp (V i) (r+a+r) b := fun {u v} h =>
      hVb i u v ((orbitBall_component_iff B hm (r+a+r) (V i) u v).mp h)
    exact D.boundComp_union_larger_scale hUb' hVb'
      ((orbitBall_component_iff B hm r (U i ∪ V i) x y).mpr hxy)

end Sharpening

universe u

/-- CJMST's clopen dimension sharpening for compact metrizable spaces.
A finite strong bound can be sharpened to an ordinary group dimension bound. -/
theorem compactClopenDADLE_of_ordinary_of_finite {G : Type u} [Group G] [Countable G]
    (B : ProperGroupBalls G) {d d' : ℕ} (ho : OrdinaryGroupAsdimLE B d)
    (hf : CompactClopenDADLE G d') : CompactClopenDADLE G d := by
  classical
  intro X _ _ _ _ hbasis hact hfree K hK
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  have hm : BorelAction G X := fun g => (hact g).measurable
  obtain ⟨r,hr⟩ := B.finite_subset K
  choose U R hU hUR using ho
  let m : ℕ → ℕ := Nat.rec 0 (fun _ a => 2*(R (r+a+r)+r+a))
  let T (n : ℕ) := r+m n+r
  let M := (Finset.range (d'+1)).sup T
  obtain ⟨W,hW,hWcover,N,hN⟩ := hf X hbasis hact hfree (B.ball M) (fun _ h => B.inv_mem h)
  let D := B.toBorelNear hm
  have hw (i : Fin (d'+1)) (x y : X) (h : TestComponent (B.ball M) (W i) x y) :
      ∃ g ∈ B.ball (M*N), g • x = y := by
    have finiteBound (z : X) : ∃ F : Finset X, F.card ≤ N ∧
        ∀ w, D.comp M (W i) z w → w ∈ F := by
      obtain ⟨F,hF,hh⟩ := hN i z
      exact ⟨F,hF,fun w hw => hh w ((orbitBall_component_iff B hm M (W i) z w).mp hw)⟩
    exact D.boundComp_of_small finiteBound ((orbitBall_component_iff B hm M (W i) x y).mpr h)
  let A (n : ℕ) := ⋃ i : Fin (d'+1), ⋃ _ : i.val < n, W i
  have hA0 : A 0 = ∅ := by
    ext x
    simp [A]
  have hAsucc {n : ℕ} (hn : n < d'+1) : A (n+1) = A n ∪ W ⟨n,hn⟩ := by
    ext x
    simp only [A,Set.mem_iUnion,Set.mem_union]
    constructor
    · rintro ⟨i,hi,hx⟩
      by_cases h : i.val < n
      · exact Or.inl ⟨i,h,hx⟩
      · have hi' : i = ⟨n,hn⟩ := Fin.ext (by simp; omega)
        exact Or.inr (hi' ▸ hx)
    · rintro (⟨i,hi,hx⟩|hx)
      · exact ⟨i,hi.trans (Nat.lt_succ_self n),hx⟩
      · exact ⟨⟨n,hn⟩,Nat.lt_succ_self n,hx⟩
  have hAtop : A (d'+1) = (Set.univ : Set X) := by
    ext x
    simp only [A,Set.mem_iUnion,Set.mem_univ,iff_true]
    obtain ⟨i,hi⟩ := hWcover x
    exact ⟨i,i.isLt,hi⟩
  have grow (n : ℕ) (hn : n ≤ d'+1) : ClopenBallCover B d r (m n) (A n) := by
    induction n with
    | zero => rw [hA0]; exact clopenBallCover_empty B d r _
    | succ n ih =>
      have hlt : n < d'+1 := hn
      let i : Fin (d'+1) := ⟨n,hlt⟩
      have hT : T n ≤ M := Finset.le_sup (f := T) (Finset.mem_range.mpr hlt)
      have hnew : ClopenBallCover B d (T n) (R (T n)) (W i) :=
        clopen_cover_on_bounded_components B hact hfree hbasis (hW i) hT (hw i)
          (U (T n)) (hU (T n)) (hUR (T n))
      rw [hAsucc hlt]
      exact clopenBallCover_union B hact (ih (Nat.le_of_succ_le hn)) hnew
  have htop := grow (d'+1) le_rfl
  rw [hAtop] at htop
  obtain ⟨V,hV,_,hVcover,hVcomp⟩ := htop
  refine ⟨V,hV,fun x => hVcover x (Set.mem_univ _),(B.ball (m (d'+1))).card,fun i x => ?_⟩
  refine ⟨(B.ball (m (d'+1))).image (fun g => g • x),Finset.card_image_le,?_⟩
  intro y hxy
  obtain ⟨g,hg,rfl⟩ := hVcomp i x y (testComponent_mono hr Subset.rfl hxy)
  exact Finset.mem_image_of_mem _ hg

end LocalHirschHyperfinite
