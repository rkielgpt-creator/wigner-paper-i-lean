module
public import WignerSupplementActualStreetLiteralAugmentedMatrixWordDot
public import WignerSupplementGeneralStreetReservedDifferenceInputDot

@[expose] public section

/-! The true coarse physical scales for either order of the
same symmetric curve, and the exact contraction rate of each
original scalar letter. The triangular mask is never transposed;
only which physical axis belongs to X or Y is switched. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Matrix InverseCutoff
open scoped Matrix.Norms.Operator Topology ContDiff

/-- first=true selects the actual X curve, first=false the half Y
curve. The author's fine-axis Boolean remains true for second
physical coordinate. -/
def paperStreetCurveAxisDot (swap first : Bool) : Bool :=
  if first then swap else !swap

def paperStreetCurvePhysicalScaleDot (r : ℝ) (p : MaskIndex) (swap first : Bool) : ℝ :=
  generalStreetAxisScaleDot (paperStreetCurveAxisDot swap first) r p

def paperStreetCurveCoarseScaleDot (r : ℝ) (i j : MaskIndex) (swap first : Bool) : ℝ :=
  max (paperStreetCurvePhysicalScaleDot r i swap first) (paperStreetCurvePhysicalScaleDot r j swap first)

theorem paperStreetCurvePhysicalScale_pos_le_dot {r : ℝ} (hr : 0<r) (i : MaskIndex)
    (swap first : Bool) :
    0<paperStreetCurvePhysicalScaleDot r i swap first ∧
      paperStreetCurvePhysicalScaleDot r i swap first≤r := by
  unfold paperStreetCurvePhysicalScaleDot generalStreetAxisScaleDot
  split
  · exact ⟨scale_pos (scale_pos hr i.1) i.2,
      (scale_le (scale_pos hr i.1).le i.2).trans (scale_le hr.le i.1)⟩
  · exact ⟨scale_pos hr i.1,scale_le hr.le i.1⟩

theorem paperStreetCurveCoarseScale_pos_le_dot {r : ℝ} (hr : 0<r) (i j : MaskIndex)
    (swap first : Bool) :
    0<paperStreetCurveCoarseScaleDot r i j swap first ∧
      paperStreetCurveCoarseScaleDot r i j swap first≤r := by
  have hi := paperStreetCurvePhysicalScale_pos_le_dot hr i swap first
  have hj := paperStreetCurvePhysicalScale_pos_le_dot hr j swap first
  exact ⟨hi.1.trans_le (le_max_left _ _),max_le hi.2 hj.2⟩

def paperStreetScalarIsXDot (swap firstPhysical : Bool) : Bool :=
  decide (firstPhysical = !swap)

theorem paperStreetCurveAxis_scalar_dot (swap physical : Bool) :
    paperStreetCurveAxisDot swap (paperStreetScalarIsXDot swap physical)= !physical := by
  cases swap <;> cases physical <;> rfl

theorem paperStreetLetterPhysicalScale_curve_dot (r : ℝ) (i j : MaskIndex)
    (k : Fin 4) (swap physical : Bool) :
    paperStreetLetterPhysicalScaleDot r i j k physical=
      paperStreetCurvePhysicalScaleDot r (paperStreetBlockMaskDot i j k)
        swap (paperStreetScalarIsXDot swap physical) := by
  rw [paperStreetCurvePhysicalScaleDot,paperStreetCurveAxis_scalar_dot]
  cases physical <;> rfl

def paperStreetNormalizedLetterRatioDot {N : ℕ} (r : ℝ) (i j : MaskIndex)
    (swap : Bool) (k : ReserveScalarIndexDot N) : ℝ :=
  paperStreetLetterPhysicalScaleDot r i j k.2.1 k.2.2 /
    paperStreetCurveCoarseScaleDot r i j swap (paperStreetScalarIsXDot swap k.2.2)

theorem paperStreetNormalizedLetterRatio_pos_le_dot {r : ℝ} (hr : 0<r) {N : ℕ} (i j : MaskIndex)
    (swap : Bool) (k : ReserveScalarIndexDot N) :
    0<paperStreetNormalizedLetterRatioDot r i j swap k ∧
      paperStreetNormalizedLetterRatioDot r i j swap k≤1 := by
  let first := paperStreetScalarIsXDot swap k.2.2
  have hC := (paperStreetCurveCoarseScale_pos_le_dot hr i j swap first).1
  rw [paperStreetNormalizedLetterRatioDot,paperStreetLetterPhysicalScale_curve_dot r i j k.2.1 swap k.2.2]
  have hs := (paperStreetCurvePhysicalScale_pos_le_dot hr (paperStreetBlockMaskDot i j k.2.1) swap first).1
  refine ⟨div_pos hs hC,(div_le_one hC).mpr ?_⟩
  have hMask : paperStreetBlockMaskDot i j k.2.1=i ∨ paperStreetBlockMaskDot i j k.2.1=j := by
    rcases k with ⟨a,l,axis⟩
    fin_cases l <;> simp [paperStreetBlockMaskDot]
  rcases hMask with h|h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

variable {d : ℕ} {H : Type*} [Group H]

/-- True normalized letter data: select the actual half curve and
sign and compose with the actual fine/coarse ratio. This passes
directly to the signed-field contraction and coefficient-array
theorems, with the same generated-space reference frame. -/
theorem paperStreetNormalizedLetter_contract_dot {N : ℕ} (ρ : H→*Mat d) (X Y : ℝ→H)
    (swap : Bool) (r τ : ℝ) (i j : MaskIndex) (flip : Bool) (k : ReserveScalarIndexDot N) :
    let U := paperStreetAugmentedFirstCurveDot ρ X swap
    let V := paperStreetAugmentedHalfCurveDot ρ Y swap
    let δc := paperStreetCurveCoarseScaleDot r i j swap true
    let ηc := paperStreetCurveCoarseScaleDot r i j swap false
    paperStreetNormalizedMatrixLetterDot ρ X Y swap r δc ηc τ i j flip k=
      (fun t=>paperSignedPureCurveDot
        (paperActualSelectedHalfCurveDot U V (δc/τ) (ηc/τ) (paperStreetScalarIsXDot swap k.2.2))
        (paperStreetBlockForwardDot flip k.2.1) (paperStreetNormalizedLetterRatioDot r i j swap k*t)) := by
  cases hs : paperStreetBlockForwardDot flip k.2.1 <;>
    by_cases hx : k.2.2 = !swap <;>
      simp [paperStreetNormalizedMatrixLetterDot,paperStreetNormalizedLetterRatioDot,
        paperStreetScalarIsXDot,paperActualSelectedHalfCurveDot,paperSignedPureCurveDot,hs,hx]

/-- The original designated fine axis corresponds to the true Y
direction precisely when the original mask is unswapped with
second-coordinate fine, or swapped with first-coordinate fine. -/
theorem paperStreetCurveFineAxis_ratio_dot (r : ℝ) (i j : MaskIndex) (swap axis : Bool) :
    (if (if swap then !axis else axis) then
      paperStreetCurvePhysicalScaleDot r i swap false/paperStreetCurveCoarseScaleDot r i j swap false
    else paperStreetCurvePhysicalScaleDot r i swap true/paperStreetCurveCoarseScaleDot r i j swap true)=
      generalStreetAxisScaleDot axis r i /
        max (generalStreetAxisScaleDot axis r i) (generalStreetAxisScaleDot axis r j) := by
  cases swap <;> cases axis <;> rfl

#print axioms paperStreetCurvePhysicalScale_pos_le_dot
#print axioms paperStreetCurveCoarseScale_pos_le_dot
#print axioms paperStreetCurveAxis_scalar_dot
#print axioms paperStreetLetterPhysicalScale_curve_dot
#print axioms paperStreetNormalizedLetterRatio_pos_le_dot
#print axioms paperStreetNormalizedLetter_contract_dot
#print axioms paperStreetCurveFineAxis_ratio_dot
end Flandrin.Graph
