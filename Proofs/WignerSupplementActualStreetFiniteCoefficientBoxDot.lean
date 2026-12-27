module
public import WignerSupplementActualContractedHalfCommonSeriesDot
public import WignerSupplementGeneralRectangularLocalAnalyticColumnsDot

@[expose] public section

/-! The compact actual geometric coefficient BOX before rank.
The true physical directions become fixed τ-scaled unit axes
in the normalized word. The fixed finite enumeration only
relabels the all-scalar physical slots; its Gram is unchanged.
Actual analytic column values and first jets on the full box
therefore give the pre-rank uniform entry bound, without
assuming any determinant lower bound on that box. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Matrix Metric
open scoped Matrix.Norms.Operator Topology ContDiff BigOperators
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

def paperStreetSlotCountDot (N : ℕ) : ℕ := Fintype.card (ReserveScalarIndexDot N)

def paperStreetSlotEquivDot (N : ℕ) : Fin (paperStreetSlotCountDot N)≃ReserveScalarIndexDot N :=
  (Fintype.equivFin (ReserveScalarIndexDot N)).symm

def paperStreetFiniteDirectionDot (N : ℕ) (k : Fin (paperStreetSlotCountDot N)) :
    Fin N→GeneralStreetBlockParamDot :=
  canonicalReserveDirectionDot N (paperStreetSlotEquivDot N k)

theorem paperStreetFiniteDirection_norm_dot (N : ℕ) (k : Fin (paperStreetSlotCountDot N)) :
    ‖paperStreetFiniteDirectionDot N k‖≤1 :=
  canonical_reserve_direction_norm_dot N _

def paperStreetFiniteSlotMatrixDot {n N : ℕ} (A : Matrix (Fin n) (ReserveScalarIndexDot N) ℝ) :
    Matrix (Fin n) (Fin (paperStreetSlotCountDot N)) ℝ :=
  Matrix.of (fun a k=>A a (paperStreetSlotEquivDot N k))

theorem paperStreetFiniteSlotMatrix_gram_dot {n N : ℕ} (A : Matrix (Fin n) (ReserveScalarIndexDot N) ℝ) :
    paperStreetFiniteSlotMatrixDot A*(paperStreetFiniteSlotMatrixDot A)ᵀ=A*Aᵀ := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.transpose_apply,paperStreetFiniteSlotMatrixDot,Matrix.of_apply]
  exact Fintype.sum_equiv (paperStreetSlotEquivDot N) _ _ (fun _=>rfl)

theorem paperStreetFiniteSlotMatrix_column_dot {n N : ℕ} (A : Matrix (Fin n) (ReserveScalarIndexDot N) ℝ)
    (k : Fin (paperStreetSlotCountDot N)) :
    paperStreetFiniteSlotMatrixDot A *ᵥ Pi.single k 1 =
      A *ᵥ Pi.single (paperStreetSlotEquivDot N k) 1 := by
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one]
  rfl

def paperStreetCoefficientArgumentDot (N : ℕ) (τ : ℝ) (k : ReserveScalarIndexDot N) :
    (Fin N→GeneralStreetBlockParamDot)→L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp (paperStreetDilatedScalarCoordinatesDot N τ)

theorem paperStreetCoefficientArgument_apply_dot (N : ℕ) (τ : ℝ) (k : ReserveScalarIndexDot N)
    (x : Fin N→GeneralStreetBlockParamDot) :
    paperStreetCoefficientArgumentDot N τ k x=τ*reserveScalarCoordinatesDot N x k := rfl

theorem paperStreetCoefficientArgument_ballFour_dot {N : ℕ} (τ R : ℝ) (hτ : 0<τ) (hR : 4*τ<R)
    (x : Fin N→GeneralStreetBlockParamDot) (hx : x∈ball 0 4) (k : ReserveScalarIndexDot N) :
    |paperStreetCoefficientArgumentDot N τ k x|<R := by
  have hn : ‖x‖<4 := by simpa only [Metric.mem_ball,dist_zero_right] using hx
  rw [paperStreetCoefficientArgument_apply_dot,abs_mul,abs_of_pos hτ]
  calc
    _ ≤ τ*‖x‖ := mul_le_mul_of_nonneg_left (reserve_scalar_coordinate_abs_dot x k) hτ.le
    _ < τ*4 := mul_lt_mul_of_pos_left hn hτ
    _ < R := by simpa only [mul_comm] using hR

/-- The true finite canonical coefficient columns in original
physical parameters, before any positive rank restriction. -/
def paperStreetCoefficientFiniteColumnsDot (n N : ℕ) (swap : Bool) (τ : ℝ)
    (θ : PaperWordCoefficientArrayDot (ReserveScalarIndexDot N) (Fin n→ℝ))
    (x : Fin N→GeneralStreetBlockParamDot) :
    Matrix (Fin n) (Fin (paperStreetSlotCountDot N)) ℝ :=
  Matrix.of (fun a k=>paperCoefficientWordColumnDot
    (fun i (z : PaperWordCoefficientArrayDot (ReserveScalarIndexDot N) (Fin n→ℝ))=>z.1 i)
    (fun i z=>z.2 i) (fun _=>0) (paperStreetCoefficientArgumentDot N τ)
    (paperStreetScalarInnerWordDot N swap) (τ • (Pi.single (paperStreetSlotEquivDot N k) 1)) θ x a)

def paperStreetCoefficientFiniteGramDot (n N : ℕ) (swap : Bool) (τ : ℝ)
    (θ : PaperWordCoefficientArrayDot (ReserveScalarIndexDot N) (Fin n→ℝ))
    (x : Fin N→GeneralStreetBlockParamDot) : ℝ :=
  let W := paperStreetCoefficientFiniteColumnsDot n N swap τ θ x
  (W*Wᵀ).det

/-- Full compact coefficient box, real analytic W and D and
joint actual directional jets on one common physical open ball.
This estimate is completely independent of the later nonzero
Gram restriction. -/
theorem paperStreetCoefficientFiniteFields_box_dot (n N : ℕ) (swap : Bool) (τ R CA KA Cw Kw : ℝ)
    (hτ : 0<τ) (hR : 4*τ<R)
    (hCA : 0≤CA) (hKA : 1≤KA) (hCw : 0≤Cw) (hKw : 1≤Kw)
    (hRA : 2*R≤KA⁻¹) (hRW : 2*R≤Kw⁻¹) :
    let Box := paperWordCoefficientBoxDot (ReserveScalarIndexDot N) (Fin n→ℝ) CA KA Cw Kw
    let U : Set (Fin N→GeneralStreetBlockParamDot) := ball 0 4
    let W := paperStreetCoefficientFiniteColumnsDot n N swap τ
    let D := paperStreetCoefficientFiniteGramDot n N swap τ
    IsCompact Box ∧
      (∀ a k,PaperJointDirectionalAnalyticDot (fun θ x=>W θ x a k) Box U) ∧
      PaperJointDirectionalAnalyticDot D Box U ∧
      ∃ B : ℝ,0≤B ∧ ∀ θ∈Box,∀ x∈closedBall (0:Fin N→GeneralStreetBlockParamDot) 3,
        ∀ a k,|W θ x a k|≤B := by
  dsimp only
  let Θ := PaperWordCoefficientArrayDot (ReserveScalarIndexDot N) (Fin n→ℝ)
  let Box := paperWordCoefficientBoxDot (ReserveScalarIndexDot N) (Fin n→ℝ) CA KA Cw Kw
  let U : Set (Fin N→GeneralStreetBlockParamDot) := ball 0 4
  let K : Set (Fin N→GeneralStreetBlockParamDot) := closedBall 0 3
  let W := paperStreetCoefficientFiniteColumnsDot n N swap τ
  let D := paperStreetCoefficientFiniteGramDot n N swap τ
  have hBox : IsCompact Box := paperWordCoefficientBox_isCompact_dot CA KA Cw Kw
  have hArgA (i : ReserveScalarIndexDot N) (_hi : i∈paperStreetScalarInnerWordDot N swap)
      (x : Fin N→GeneralStreetBlockParamDot) (hx : x∈U) :
      |(0:ℝ)+paperStreetCoefficientArgumentDot N τ i x|<1/(2*KA) := by
    rw [zero_add]
    have hEq : 1/(2*KA)=KA⁻¹/2 := by field_simp [show KA≠0 by linarith]
    exact (paperStreetCoefficientArgument_ballFour_dot τ R hτ hR x hx i).trans_le (by rw [hEq]; linarith)
  have hArgW (i : ReserveScalarIndexDot N) (_hi : i∈paperStreetScalarInnerWordDot N swap)
      (x : Fin N→GeneralStreetBlockParamDot) (hx : x∈U) :
      |(0:ℝ)+paperStreetCoefficientArgumentDot N τ i x|<1/(2*Kw) := by
    rw [zero_add]
    have hEq : 1/(2*Kw)=Kw⁻¹/2 := by field_simp [show Kw≠0 by linarith]
    exact (paperStreetCoefficientArgument_ballFour_dot τ R hτ hR x hx i).trans_le (by rw [hEq]; linarith)
  have hW (a : Fin n) (k : Fin (paperStreetSlotCountDot N)) :
      PaperJointDirectionalAnalyticDot (fun θ x=>W θ x a k) Box U := by
    have hCol := paperCoefficientWordColumn_jointDirectionalAnalytic_dot
      (fun i (z : Θ)=>z.1 i) (fun i (z : Θ)=>z.2 i) (fun _=>0)
      (paperStreetCoefficientArgumentDot N τ) (paperStreetScalarInnerWordDot N swap)
      (τ • (Pi.single (paperStreetSlotEquivDot N k) 1)) Box U CA KA Cw Kw hCA hKA hCw hKw
      (fun i _=>((continuous_apply i).comp continuous_fst).continuousOn)
      (fun i _=>((continuous_apply i).comp continuous_snd).continuousOn)
      (fun i _ θ hθ=>hθ.1 i) (fun i _ θ hθ=>hθ.2 i) hArgA hArgW
    exact paperJointDirectionalAnalytic_clm_dot (ContinuousLinearMap.proj a) hCol
  have hD : PaperJointDirectionalAnalyticDot D Box U :=
    paperJointDirectionalAnalytic_gramDet_dot W Box U hW
  have hKU : K⊆U := closedBall_subset_ball (by norm_num)
  have hSub : Box×ˢK⊆Box×ˢU := fun z hz=>⟨hz.1,hKU hz.2⟩
  have hValue (a : Fin n) (k : Fin (paperStreetSlotCountDot N)) :
      ContinuousOn (fun z : Θ×(Fin N→GeneralStreetBlockParamDot)=>W z.1 z.2 a k) (Box×ˢK) := by
    refine (((hW a k).jets 0 (0:Fin N→GeneralStreetBlockParamDot)).mono hSub).congr ?_
    intro z _
    simp only [paperDirectionalJetDot,iteratedDeriv_zero,zero_smul,add_zero]
  have hLine (a : Fin n) (k j : Fin (paperStreetSlotCountDot N)) :
      ContinuousOn (fun z : Θ×(Fin N→GeneralStreetBlockParamDot)=>
        deriv (fun t : ℝ=>W z.1 (z.2+t•paperStreetFiniteDirectionDot N j) a k) 0) (Box×ˢK) := by
    refine (((hW a k).jets 1 (paperStreetFiniteDirectionDot N j)).mono hSub).congr ?_
    intro z _
    simp only [paperDirectionalJetDot,iteratedDeriv_one]
  obtain ⟨W',B,hB,_,hSame,_,hBound,_⟩ :=
    generalRectangularLocalAnalyticColumns_extend_dot W Box U 3 (by norm_num) hBox isOpen_ball hKU
      (paperStreetFiniteDirectionDot N) (fun θ hθ a k x hx=>(hW a k).analytic θ hθ x hx)
      hValue hLine
  exact ⟨hBox,hW,hD,B,hB,fun θ hθ x hx a k=>by
    have hh := hBound θ hθ x hx a k
    rw [hSame θ hθ x hx] at hh
    exact hh⟩

/-- Exact actual coefficient W equals the true physical normalized
word Jacobian, with only its fixed all-slot column enumeration.
The true τ-scaled normalized direction is present in both. -/
theorem paperStreetCoefficientFiniteFields_actual_eq_dot {d n N : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin n) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (Z : ReserveScalarIndexDot N→ℝ→Mat d) (swap : Bool) (τ : ℝ) (x : Fin N→GeneralStreetBlockParamDot)
    (hA : ∀ i,HasSum (fun k=>(paperStreetCoefficientArgumentDot N τ i x)^k •
      (paperActualWordCoefficientArrayDot G b q Z).1 i k)
      (paperActualBasisRightAdjointDot G b q (Z i (paperStreetCoefficientArgumentDot N τ i x))))
    (hw : ∀ i,HasSum (fun k=>(paperStreetCoefficientArgumentDot N τ i x)^k •
      (paperActualWordCoefficientArrayDot G b q Z).2 i k)
      (paperBasisAmbientCoordinateDot G b q
        (paperMatrixRightBodyDot (Z i) (paperStreetCoefficientArgumentDot N τ i x)))) :
    paperStreetCoefficientFiniteColumnsDot n N swap τ (paperActualWordCoefficientArrayDot G b q Z) x=
      paperStreetFiniteSlotMatrixDot
        (paperStreetActualPhysicalWordMatrixDot G b q (paperStreetScalarInnerWordDot N swap) Z τ x) := by
  ext a k
  have h := paperActualWordCoefficientColumn_eq_dot G b q Z (fun _=>0)
    (paperStreetCoefficientArgumentDot N τ) (paperStreetScalarInnerWordDot N swap)
    (τ • (Pi.single (paperStreetSlotEquivDot N k) 1)) x
    (fun i _=>by simpa only [zero_add,paperActualWordCoefficientArrayDot] using hA i)
    (fun i _=>by simpa only [zero_add,paperActualWordCoefficientArrayDot] using hw i)
  have hC := congrArg (fun v : Fin n→ℝ=>v a) h
  simpa only [paperStreetCoefficientFiniteColumnsDot,Matrix.of_apply,paperStreetFiniteSlotMatrixDot,
    paperStreetActualPhysicalWordMatrixDot,paperStreetActualPhysicalWordColumnsDot,
    ContinuousLinearMap.comp_apply,paperStreetDilatedScalarCoordinates_canonical_dot,
    zero_add,paperStreetCoefficientArgumentDot,ContinuousLinearMap.proj_apply] using hC

theorem paperStreetCoefficientFiniteFields_actual_gram_dot {n N : ℕ}
    (A : Matrix (Fin n) (ReserveScalarIndexDot N) ℝ) :
    (paperStreetFiniteSlotMatrixDot A*(paperStreetFiniteSlotMatrixDot A)ᵀ).det=(A*Aᴴ).det := by
  rw [paperStreetFiniteSlotMatrix_gram_dot]
  have h : Aᴴ=Aᵀ := by ext a k; simp [Matrix.conjTranspose_apply,Matrix.transpose_apply]
  rw [h]

#print axioms paperStreetFiniteDirection_norm_dot
#print axioms paperStreetFiniteSlotMatrix_gram_dot
#print axioms paperStreetFiniteSlotMatrix_column_dot
#print axioms paperStreetCoefficientArgument_apply_dot
#print axioms paperStreetCoefficientArgument_ballFour_dot
#print axioms paperStreetCoefficientFiniteFields_box_dot
#print axioms paperStreetCoefficientFiniteFields_actual_eq_dot
#print axioms paperStreetCoefficientFiniteFields_actual_gram_dot
end Flandrin.Graph
