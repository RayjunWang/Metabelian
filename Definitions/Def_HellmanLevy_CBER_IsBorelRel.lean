import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace HellmanLevy.CBER

/-- A relation `E` on a measurable space `X` is **Borel** if its graph
`{(x, y) | x E y}` is a measurable subset of `X × X`.
Hellman–Levy, *Equilibria Existence in Bayesian Games: Climbing the Countable Borel Equivalence
Relation Hierarchy*, author's manuscript (2020-07-14), §2.1, p.6.

**Formalization Note** The paper's Polish space with its Borel σ-algebra is replaced by any
measurable space; the theorems of the mission assume `StandardBorelSpace`. -/
def IsBorelRel {X : Type*} [MeasurableSpace X] (E : X → X → Prop) : Prop :=
  MeasurableSet {p : X × X | E p.1 p.2}

end HellmanLevy.CBER
