module

public import WignerPaperISteinStreetActualSelectedPureWordCoordinateDot
public import WignerSupplementActualIntrinsicNormalizedPureFieldsDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open scoped BigOperators Ring

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- The actual pure radial fields of the intrinsic analytic
group curve, for the literal original X and literal square Y²,
give precisely each selected original graded word coordinate
in the SAME genuine maximum basis of the actual generated Lie
algebra. The generic original-word scaling and basis theorem
are reused; the actual physical coefficient identity supplies
its inputs. There is no faithful matrix representation or
ambient full-rank hypothesis. -/
theorem intrinsicActualSelectedPureWord_coordinate_dot {m : ℕ}
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    letI : LieRing E := intrinsicChartLieRingDot C
    letI : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
    let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
    let Xc := fun n=>W n 0
    let Yc := fun n=>W 0 n
    let P := paperGeneratedPureLieDot Xc Yc
    ∀ q : E→ₗ[ℝ]P,(∀ z : P,q (z:E)=z)→
      ∀ b : Module.Basis (Fin m) ℝ P,∀ S : Finset PureBigradedBracketWordDot,
        let v := fun k : S=>paperGeneratedPureWordDot Xc Yc k.1
        let deg := fun k : S=>pureWordDegreeDot k.1
        ∀ ρ K : ℝ,∀ F : PaperAdmissibleScaledFrameDot b v deg ρ K,
          let bF := paperAdmissibleFrameBasisDot b v deg F
          let J := paperNormalizedBracketCLMDot (paperBasisAdOperatorDot bF)
          let L := fun axis : Bool=>ordinaryTaylorCoeffDot
            (intrinsicActualBasisRadialBodyDot C bF q (intrinsicSelectedPureCurveDot X Y F.δ F.η axis))
          ∀ j : Fin m,pureWordEvalDot (forgetContinuousBracketDot J) (L true) (L false) (F.pick j).1 =
            (Pi.single j (1:ℝ) : Fin m→ℝ) := by
  let : LieRing E := intrinsicChartLieRingDot C
  let : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
  dsimp only
  intro q hq b S ρ K F j
  let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
  let Xc := fun n=>W n 0
  let Yc := fun n=>W 0 n
  let v := fun k : S=>paperGeneratedPureWordDot Xc Yc k.1
  let deg := fun k : S=>pureWordDegreeDot k.1
  let bF := paperAdmissibleFrameBasisDot b v deg F
  let J := paperNormalizedBracketCLMDot (paperBasisAdOperatorDot bF)
  let L := fun axis : Bool=>ordinaryTaylorCoeffDot
    (intrinsicActualBasisRadialBodyDot C bF q (intrinsicSelectedPureCurveDot X Y F.δ F.η axis))
  change pureWordEvalDot (forgetContinuousBracketDot J) (L true) (L false) (F.pick j).1=_
  have hXc : L true=fun n=>bF.equivFun (q (F.δ^n • Xc n)) := by
    funext n
    exact (intrinsicActualBasisRadial_pure_coeff_dot C bF q X Y hX hY F.δ F.η n).1
  have hYc : L false=fun n=>bF.equivFun (q (F.η^n • Yc n)) := by
    funext n
    exact (intrinsicActualBasisRadial_pure_coeff_dot C bF q X Y hX hY F.δ F.η n).2
  rw [hXc,hYc]
  exact paperAdmissibleFrame_selected_pureWord_coordinate_dot Xc Yc b q hq S F j

#print axioms intrinsicActualSelectedPureWord_coordinate_dot

end Wigner.Supplement51.Parametric
