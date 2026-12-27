module

public import WignerSupplementActualSampledCommonPositiveReserveRepresentationDot
public import WignerSupplementActualMatrixCentralAugmentationDot

@[expose] public section
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot Matrix
open scoped Matrix.Norms.Operator
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

/-- Concrete actual matrix representation of the augmented
unit-matrix group, including both literal additive central coordinates.
No external representation of the matrix group is postulated. -/
def paperActualAugmentedStreetMatrixDot {d : ℕ}
    (z : GeneralStreetSpaceDot ((Mat d)ˣ)) : Mat (d+2) :=
  paperCentralAugmentMatrixDot (z.1:Mat d) z.2.1 z.2.2

theorem paperActualAugmentedStreetMatrix_one_dot (d : ℕ) :
    paperActualAugmentedStreetMatrixDot (generalStreetGroupOneDot : GeneralStreetSpaceDot ((Mat d)ˣ))=1 :=
  paperCentralAugmentMatrix_one_dot d

theorem paperActualAugmentedStreetMatrix_mul_dot {d : ℕ}
    (a b : GeneralStreetSpaceDot ((Mat d)ˣ)) :
    paperActualAugmentedStreetMatrixDot (generalStreetGroupMulDot a b)=
      paperActualAugmentedStreetMatrixDot a*paperActualAugmentedStreetMatrixDot b := by
  change paperCentralAugmentMatrixDot (↑(a.1*b.1):Mat d) (a.2.1+b.2.1) (a.2.2+b.2.2) =
    paperCentralAugmentMatrixDot (a.1:Mat d) a.2.1 a.2.2 *
      paperCentralAugmentMatrixDot (b.1:Mat d) b.2.1 b.2.2
  rw [Units.val_mul,paperCentralAugmentMatrix_mul_dot]

def paperSymmetricUnitCurveDot {d : ℕ} (X Y : ℝ→(Mat d)ˣ) (z : ℝ×ℝ) : (Mat d)ˣ :=
  Y z.2 * X z.1 * Y z.2

def paperCentralAugmentedFirstPureDot {d : ℕ} (X : ℝ→(Mat d)ˣ) (t : ℝ) : Mat (d+2) :=
  paperCentralAugmentMatrixDot (X t:Mat d) t 0

def paperCentralAugmentedHalfSecondPureDot {d : ℕ} (Y : ℝ→(Mat d)ˣ) (t : ℝ) : Mat (d+2) :=
  paperCentralAugmentMatrixDot (Y t:Mat d) 0 (t/2)

/-- The actual coarser positive reserve atom maps to the same
centrally augmented X or true square Y² pure curve used by the
normalized rank construction. The second half contributes exactly
half its central coordinate, not the whole coordinate. -/
theorem paperActualAugmentedCoarsePureAtom_eq_dot {d : ℕ}
    (X Y : ℝ→(Mat d)ˣ) (hX₀ : X 0=1) (hY₀ : Y 0=1)
    (r : ℝ) (i j : MaskIndex) (axis : Bool) (t : ℝ) :
    paperActualAugmentedStreetMatrixDot
      (sampledCoarseAugmentedAtomDot (paperSymmetricUnitCurveDot X Y) r i j axis t) =
      paperActualSelectedPureCurveDot (paperCentralAugmentedFirstPureDot X)
        (paperCentralAugmentedHalfSecondPureDot Y)
        (sampledCoarseAxisScaleDot true r i j) (sampledCoarseAxisScaleDot false r i j) axis t := by
  cases axis
  · let s := sampledCoarseAxisScaleDot false r i j*t
    change paperCentralAugmentMatrixDot (↑(Y s*X 0*Y s):Mat d) 0 s =
      paperCentralAugmentMatrixDot (Y s:Mat d) 0 (s/2) *
        paperCentralAugmentMatrixDot (Y s:Mat d) 0 (s/2)
    rw [hX₀,mul_one,Units.val_mul,paperCentralAugmentMatrix_mul_dot]
    congr 1 <;> ring
  · let s := sampledCoarseAxisScaleDot true r i j*t
    change paperCentralAugmentMatrixDot (↑(Y 0*X s*Y 0):Mat d) s 0 =
      paperCentralAugmentMatrixDot (X s:Mat d) s 0
    rw [hY₀,one_mul,mul_one]

/-- Concrete pointwise representation of the literal positive word
selected by the sampled loop witness, including central translation.
The actual word has exactly the signed original-axis factor order and
positive reserve block padding already verified algebraically. -/
theorem paperActualAugmentedSampledPositiveReserve_eq_dot {d m N : ℕ}
    (X Y : ℝ→(Mat d)ˣ) (hX₀ : X 0=1) (hY₀ : Y 0=1)
    (r : ℝ) (i j : MaskIndex) (flip : Bool) (h : ℝ)
    (U : PureAxisSampleDot N→(Mat (d+2))ˣ)
    (hU : ∀ k, (U k:Mat (d+2)) =
      paperActualSelectedPureCurveDot (paperCentralAugmentedFirstPureDot X)
        (paperCentralAugmentedHalfSecondPureDot Y)
        (sampledCoarseAxisScaleDot true r i j) (sampledCoarseAxisScaleDot false r i j)
        k.1 (sampledPureAxisTimeDot h k))
    (z : PureAxisColumnDot m N→ℝ) :
    paperActualAugmentedStreetMatrixDot
      (generalStreetInnerWordDot (paperSymmetricUnitCurveDot X Y) r i j flip
        (sampledCommonReserveCountDot (d:=m) (N:=N) h)
        (sampledCommonReserveParamsDot h r i j flip z)) =
      sampledCommonIdentityLoopWordDot (d:=m) U U
        (fun k => paperActualSelectedPureCurveDot (paperCentralAugmentedFirstPureDot X)
          (paperCentralAugmentedHalfSecondPureDot Y)
          (sampledCoarseAxisScaleDot true r i j) (sampledCoarseAxisScaleDot false r i j) k.1)
        (sampledPureAxisTimeDot h) z := by
  have hg : paperSymmetricUnitCurveDot X Y 0=1 := by simp [paperSymmetricUnitCurveDot,hX₀,hY₀]
  exact sampled_common_positive_reserve_representation_dot
    (paperSymmetricUnitCurveDot X Y) hg r i j flip h paperActualAugmentedStreetMatrixDot
    (paperActualAugmentedStreetMatrix_one_dot d) paperActualAugmentedStreetMatrix_mul_dot
    (paperActualSelectedPureCurveDot (paperCentralAugmentedFirstPureDot X)
      (paperCentralAugmentedHalfSecondPureDot Y)
      (sampledCoarseAxisScaleDot true r i j) (sampledCoarseAxisScaleDot false r i j))
    (paperActualAugmentedCoarsePureAtom_eq_dot X Y hX₀ hY₀ r i j) U hU z

#print axioms paperActualAugmentedStreetMatrix_one_dot
#print axioms paperActualAugmentedStreetMatrix_mul_dot
#print axioms paperActualAugmentedCoarsePureAtom_eq_dot
#print axioms paperActualAugmentedSampledPositiveReserve_eq_dot

end Flandrin.Graph
