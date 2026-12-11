import MetabelianProof.Assembly
import MetabelianProof.CoreLength
import MetabelianProof.CoverPiece
import MetabelianProof.CutAbelianPaths
import MetabelianProof.RecursiveExhaustion

set_option autoImplicit false

namespace MetabelianHyperfinite

/-- Theorem 1.1. Every Borel action of a countable metabelian group
on a standard Borel space induces a hyperfinite orbit equivalence relation. -/
theorem metabelianOrbit_hyperfinite (G X : Type*) [Group G] [Countable G]
    [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul G X] (hG : IsMulCommutative (commutator G)) :
    HellmanLevy.CBER.IsHyperfinite (MulAction.orbitRel G X).r := by
  classical
  let A := commutator G
  letI : IsMulCommutative A := hG
  letI : IsMulCommutative (G ⧸ A) := inferInstanceAs (IsMulCommutative (Abelianization G))
  let Q := QuotientStages.ofCountable A
  let L := ProperIntegerLength.ofCountable G
  have cut : HasAbelianCut G X A := cutAbelianPaths G X A
  choose e he using Q.exists_stageDADBound
  have cover : StageCoverBound G X A Q L (fun n => 2 * (6 ^ e n + 1)) := by
    refine stageCoverBound_of_pieces Q L (fun n => 6 ^ e n) ?_
    intro n m hn hnm C W hC hW hC₁ hInv P _
    obtain ⟨C',hC',k,hk,hPiece⟩ := exists_stagePieceCover cut Q L n m hn hnm P C W
      hC hW hC₁ (fun _ hg => hInv hg) (6 ^ e n) (he n (Q.stageStabilizer n P.val))
    exact ⟨C',k,hC',hk,hPiece⟩
  obtain ⟨U,hU,E,F,hE,hF,hEevent,hFevent⟩ := Recursive.twoExhaustions Q L cover
  exact hyperfinite_of_two_exhaustions U hU E F hE hF hEevent hFevent

end MetabelianHyperfinite
