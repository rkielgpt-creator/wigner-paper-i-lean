module
public import WignerSupplementActualIntrinsicStreetPhysicalWordDot
public import WignerSupplementActualStreetFiniteCoefficientBoxDot

@[expose] public section

/-! Literal physical normalized right-column matrix in the
actual augmented intrinsic group; the same τ is used in the
argument and derivative direction, exactly once each. The
coefficient-generated word grammar agrees with the real
ordered finite word including repeated scalar occurrences.
The existing generic full coefficient BOX theorem gives
the uniform entry cap before any sampled rank restriction. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet Flandrin.Graph
open Set Filter Matrix Metric
open scoped Topology BigOperators

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- Generic normalized actual signed contracted field of one
literal independent scalar letter. -/
def intrinsicContractedAdjointFieldDot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (Z : ℝ→G) (b : Bool) (a : ℝ) :
    ℝ→(Fin m→ℝ)→L[ℝ](Fin m→ℝ) :=
  oneParamContractedAdjointAtomDot
    (intrinsicActualBasisForwardAdjointDot C P B q Z)
    (intrinsicActualBasisInverseAdjointDot C P B q Z) b a

def intrinsicContractedRightFieldDot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (Z : ℝ→G) (b : Bool) (a : ℝ) :
    ℝ→Fin m→ℝ :=
  oneParamContractedRightBodyAtomDot
    (intrinsicActualBasisForwardAdjointDot C P B q Z)
    (intrinsicActualBasisLeftBodyDot C B q Z) b a

def intrinsicActualContractedWordColumnsDot {I : Type*} [Fintype I] {m : ℕ}
    (P : Submodule ℝ E) (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P)
    (Z : I→ℝ→G) (b : I→Bool) (a : I→ℝ) (L : List I) (x : I→ℝ) :
    (I→ℝ)→L[ℝ](Fin m→ℝ) :=
  paperNormalizedRightWordColumnsDot
    (fun i=>intrinsicContractedAdjointFieldDot C P B q (Z i) (b i) (a i) (x i))
    (fun i=>intrinsicContractedRightFieldDot C P B q (Z i) (b i) (a i) (x i)) L

/-- Genuine actual right-increment derivative with the
normalized contracted field recursion. The only local inputs
are those already proved on the original actual scaled curves;
every occurrence in the literal list is retained. -/
theorem intrinsicActualContractedWord_normalized_rightIncrement_dot {I : Type*} [Fintype I] {m : ℕ}
    (P : Submodule ℝ E) (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P)
    (hq : ∀ z : P,q (z:E)=z)
    (Z : I→ℝ→G) (b : I→Bool) (a : I→ℝ) (L : List I) (x v : I→ℝ)
    (hZ : ∀ i,Continuous (Z i))
    (hLocal : ∀ i,IntrinsicActualLocalCurvePointDot C P (Z i) (a i*x i)) :
    let Zs := fun i=>intrinsicContractedSignedCurveDot (Z i) (b i) (a i)
    HasDerivAt (fun t : ℝ=>C.chart (intrinsicActualOrderedWordDot Zs L (x+t•v)*
      (intrinsicActualOrderedWordDot Zs L x)⁻¹))
      (intrinsicBasisAmbientEmbeddingDot P B
        (intrinsicActualContractedWordColumnsDot C P B q Z b a L x v)) 0 := by
  let Zs := fun i=>intrinsicContractedSignedCurveDot (Z i) (b i) (a i)
  let w := fun i=>intrinsicContractedSignedRightAmbientDot C (Z i) (b i) (a i) (x i)
  have hD (i : I) : HasDerivAt (fun t : ℝ=>C.chart (Zs i (x i+t)*(Zs i (x i))⁻¹)) (w i) 0 :=
    intrinsicContractedSignedCurve_rightIncrement_hasDerivAt_dot C P (Z i) (hZ i)
      (b i) (a i) (x i) (hLocal i)
  have hLoc (i : I) := intrinsicContractedSignedCurve_local_data_dot C P (Z i) (b i) (a i) (x i) (hLocal i)
  have h := intrinsicActualOrderedWord_normalized_rightIncrement_dot C P B q hq Zs L x v w
    (fun i _=>intrinsicContractedSignedCurve_continuous_dot (Z i) (hZ i) (b i) (a i))
    (fun i _=>hD i) (fun i _=>(hLoc i).2.2.2.1) (fun i _=>(hLoc i).1)
    (fun i _=>(hLoc i).2.1)
  have hAeq : (fun i=>intrinsicBasisAdjointTransportCLMDot P B q
      (oneParamActualGroupAdDot C (Zs i (x i))))=
      (fun i=>intrinsicContractedAdjointFieldDot C P B q (Z i) (b i) (a i) (x i)) := by
    funext i
    exact intrinsicContractedSignedAdjoint_actual_eq_dot C P B q (Z i) (b i) (a i) (x i)
  have hweq : (fun i=>intrinsicBasisAmbientCoordinateDot B q (w i))=
      (fun i=>intrinsicContractedRightFieldDot C P B q (Z i) (b i) (a i) (x i)) := by
    funext i
    exact intrinsicContractedSignedRightBody_actual_eq_dot C P B q hq (Z i) (b i) (a i) (x i) (hLocal i)
  dsimp only at h ⊢
  rw [hAeq,hweq] at h
  exact h

/-- Actual signed-atom ordinary coefficient family. The array
contains the complete literal per-slot fields; it is not a
proxy coefficient space or a group assigned to limits. -/
def intrinsicContractedWordCoefficientArrayDot {I : Type*} {m : ℕ}
    (P : Submodule ℝ E) (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P)
    (Z : I→ℝ→G) (b : I→Bool) (a : I→ℝ) :
    PaperWordCoefficientArrayDot I (Fin m→ℝ) :=
  ((fun i=>ordinaryTaylorCoeffDot (intrinsicContractedAdjointFieldDot C P B q (Z i) (b i) (a i))),
    (fun i=>ordinaryTaylorCoeffDot (intrinsicContractedRightFieldDot C P B q (Z i) (b i) (a i))))

/-- Exact actual coefficient array membership in the common
geometric BOX. No determinant positivity assumption occurs. -/
theorem intrinsicContractedWordCoefficientArray_mem_dot {I : Type*} {m : ℕ}
    (P : Submodule ℝ E) (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P)
    (Z : I→ℝ→G) (b : I→Bool) (a : I→ℝ) (D K : ℝ)
    (h : ∀ i n,
      ‖ordinaryTaylorCoeffDot (intrinsicContractedAdjointFieldDot C P B q (Z i) (b i) (a i)) n‖≤D*K^n ∧
      ‖ordinaryTaylorCoeffDot (intrinsicContractedRightFieldDot C P B q (Z i) (b i) (a i)) n‖≤D*K^n) :
    intrinsicContractedWordCoefficientArrayDot C P B q Z b a∈
      paperWordCoefficientBoxDot I (Fin m→ℝ) D K D K :=
  ⟨fun i n=>(h i n).1,fun i n=>(h i n).2⟩

/-- Actual normalized right-log operator in the ORIGINAL
physical block parameters, with the fixed τ dilation on the
actual coordinate argument and the true derivative direction. -/
def intrinsicStreetActualPhysicalWordColumnsDot {m N : ℕ}
    (P : Submodule ℝ E) (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P)
    (Z : ReserveScalarIndexDot N→ℝ→G) (b : ReserveScalarIndexDot N→Bool)
    (a : ReserveScalarIndexDot N→ℝ) (swap : Bool) (τ : ℝ)
    (p : Fin N→GeneralStreetBlockParamDot) : (Fin N→GeneralStreetBlockParamDot)→L[ℝ](Fin m→ℝ) :=
  (intrinsicActualContractedWordColumnsDot C P B q Z b a
    (paperStreetScalarInnerWordDot N swap) (paperStreetDilatedScalarCoordinatesDot N τ p)).comp
      (paperStreetDilatedScalarCoordinatesDot N τ)

def intrinsicStreetActualPhysicalWordMatrixDot {m N : ℕ}
    (P : Submodule ℝ E) (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P)
    (Z : ReserveScalarIndexDot N→ℝ→G) (b : ReserveScalarIndexDot N→Bool)
    (a : ReserveScalarIndexDot N→ℝ) (swap : Bool) (τ : ℝ)
    (p : Fin N→GeneralStreetBlockParamDot) : Matrix (Fin m) (ReserveScalarIndexDot N) ℝ :=
  Matrix.of (fun i k=>intrinsicStreetActualPhysicalWordColumnsDot C P B q Z b a swap τ p
    (canonicalReserveDirectionDot N k) i)

/-- The actual physical normalized word derivative through
identity, in the original physical directions. No matrix
derivative or arbitrary faithful representation is used. -/
theorem intrinsicStreetActualPhysicalWord_rightIncrement_dot {m N : ℕ}
    (P : Submodule ℝ E) (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P)
    (hq : ∀ z : P,q (z:E)=z)
    (Z : ReserveScalarIndexDot N→ℝ→G) (b : ReserveScalarIndexDot N→Bool)
    (a : ReserveScalarIndexDot N→ℝ) (swap : Bool) (τ : ℝ)
    (p v : Fin N→GeneralStreetBlockParamDot) (hZ : ∀ i,Continuous (Z i))
    (hLocal : ∀ i,IntrinsicActualLocalCurvePointDot C P (Z i)
      (a i*(paperStreetDilatedScalarCoordinatesDot N τ p i))) :
    let Zs := fun i=>intrinsicContractedSignedCurveDot (Z i) (b i) (a i)
    let F := fun u=>intrinsicActualOrderedWordDot Zs (paperStreetScalarInnerWordDot N swap)
      (paperStreetDilatedScalarCoordinatesDot N τ u)
    HasDerivAt (fun t : ℝ=>C.chart (F (p+t•v)*(F p)⁻¹))
      (intrinsicBasisAmbientEmbeddingDot P B
        (intrinsicStreetActualPhysicalWordColumnsDot C P B q Z b a swap τ p v)) 0 := by
  let D := paperStreetDilatedScalarCoordinatesDot N τ
  let Zs := fun i=>intrinsicContractedSignedCurveDot (Z i) (b i) (a i)
  let L := paperStreetScalarInnerWordDot N swap
  let F := fun u=>intrinsicActualOrderedWordDot Zs L (D u)
  have h := intrinsicActualContractedWord_normalized_rightIncrement_dot C P B q hq Z b a L
    (D p) (D v) hZ hLocal
  have he : (fun t : ℝ=>C.chart (F (p+t•v)*(F p)⁻¹))=
    (fun t : ℝ=>C.chart (intrinsicActualOrderedWordDot Zs L (D p+t•D v)*
      (intrinsicActualOrderedWordDot Zs L (D p))⁻¹)) := by
    funext t
    simp only [F,map_add,map_smul]
  dsimp only at h ⊢
  change HasDerivAt (fun t : ℝ=>C.chart (F (p+t•v)*(F p)⁻¹))
    (intrinsicBasisAmbientEmbeddingDot P B
      (intrinsicStreetActualPhysicalWordColumnsDot C P B q Z b a swap τ p v)) 0
  rw [he]
  exact h

/-- Exact equality of the existing finite-slot coefficient
matrix to the actual full physical normalized right columns
when the true per-slot analytic series represent the actual
fields. The matrix is only a coordinate array, not an ambient
matrix group model. -/
theorem intrinsicStreetActualPhysicalWordMatrix_eq_coeff_dot {m N : ℕ}
    (P : Submodule ℝ E) (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P)
    (Z : ReserveScalarIndexDot N→ℝ→G) (b : ReserveScalarIndexDot N→Bool)
    (a : ReserveScalarIndexDot N→ℝ) (swap : Bool) (τ : ℝ) (p : Fin N→GeneralStreetBlockParamDot)
    (hA : ∀ i,(paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot
        (intrinsicContractedAdjointFieldDot C P B q (Z i) (b i) (a i)))).sum
          (paperStreetCoefficientArgumentDot N τ i p)=
      intrinsicContractedAdjointFieldDot C P B q (Z i) (b i) (a i)
        (paperStreetCoefficientArgumentDot N τ i p))
    (hw : ∀ i,(paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot
        (intrinsicContractedRightFieldDot C P B q (Z i) (b i) (a i)))).sum
          (paperStreetCoefficientArgumentDot N τ i p)=
      intrinsicContractedRightFieldDot C P B q (Z i) (b i) (a i)
        (paperStreetCoefficientArgumentDot N τ i p)) :
    paperStreetCoefficientFiniteColumnsDot m N swap τ
      (intrinsicContractedWordCoefficientArrayDot C P B q Z b a) p=
      paperStreetFiniteSlotMatrixDot
        (intrinsicStreetActualPhysicalWordMatrixDot C P B q Z b a swap τ p) := by
  let θ := intrinsicContractedWordCoefficientArrayDot C P B q Z b a
  let D := paperStreetDilatedScalarCoordinatesDot N τ
  let A := fun i=>intrinsicContractedAdjointFieldDot C P B q (Z i) (b i) (a i) (D p i)
  let w := fun i=>intrinsicContractedRightFieldDot C P B q (Z i) (b i) (a i) (D p i)
  have hA' : (fun i : ReserveScalarIndexDot N=>
      (paperScalarCoefficientFormalSeriesDot (θ.1 i)).sum (0+paperStreetCoefficientArgumentDot N τ i p))=A := by
    funext i
    change (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot
      (intrinsicContractedAdjointFieldDot C P B q (Z i) (b i) (a i)))).sum
        (0+paperStreetCoefficientArgumentDot N τ i p)=_
    rw [zero_add,hA i]; rfl
  have hw' : (fun i : ReserveScalarIndexDot N=>
      (paperScalarCoefficientFormalSeriesDot (θ.2 i)).sum (0+paperStreetCoefficientArgumentDot N τ i p))=w := by
    funext i
    change (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot
      (intrinsicContractedRightFieldDot C P B q (Z i) (b i) (a i)))).sum
        (0+paperStreetCoefficientArgumentDot N τ i p)=_
    rw [zero_add,hw i]; rfl
  ext i k
  simp only [paperStreetCoefficientFiniteColumnsDot,Matrix.of_apply,paperStreetFiniteSlotMatrixDot,
    intrinsicStreetActualPhysicalWordMatrixDot,intrinsicStreetActualPhysicalWordColumnsDot,
    ContinuousLinearMap.comp_apply,paperStreetDilatedScalarCoordinates_canonical_dot,
    paperCoefficientWordColumnDot]
  rw [hA',hw']; rfl

/-- The actual entry bound is already supplied by the generic
full compact BOX on the physical radius-three cube. This
precedes ANY rank or chart-analytic determinant positivity
input and retains all true canonical directions. -/
theorem intrinsicStreetActualPhysicalWordMatrix_entry_box_dot {m N : ℕ}
    (swap : Bool) (τ R D K : ℝ)
    (hτ : 0<τ) (hR : 4*τ<R) (hD : 0≤D) (hK : 1≤K) (hRK : 2*R≤K⁻¹) :
    ∃ M : ℝ,0≤M ∧
      ∀ (P : Submodule ℝ E) (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P)
        (Z : ReserveScalarIndexDot N→ℝ→G) (b : ReserveScalarIndexDot N→Bool)
        (a : ReserveScalarIndexDot N→ℝ),
        (∀ i n,‖ordinaryTaylorCoeffDot (intrinsicContractedAdjointFieldDot C P B q (Z i) (b i) (a i)) n‖≤D*K^n ∧
          ‖ordinaryTaylorCoeffDot (intrinsicContractedRightFieldDot C P B q (Z i) (b i) (a i)) n‖≤D*K^n) →
        (∀ i t,t∈Ioo (-R) R →
          (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot
            (intrinsicContractedAdjointFieldDot C P B q (Z i) (b i) (a i)))).sum t=
            intrinsicContractedAdjointFieldDot C P B q (Z i) (b i) (a i) t ∧
          (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot
            (intrinsicContractedRightFieldDot C P B q (Z i) (b i) (a i)))).sum t=
            intrinsicContractedRightFieldDot C P B q (Z i) (b i) (a i) t) →
        ∀ p∈closedBall (0:Fin N→GeneralStreetBlockParamDot) 3,
          ∀ i k,|intrinsicStreetActualPhysicalWordMatrixDot C P B q Z b a swap τ p i k|≤M := by
  obtain ⟨_,_,_,M,hM,hBound⟩ :=
    paperStreetCoefficientFiniteFields_box_dot m N swap τ R D K D K hτ hR hD hK hD hK hRK hRK
  refine ⟨M,hM,?_⟩
  intro P B q Z b a hGeom hSeries p hp i k
  let θ := intrinsicContractedWordCoefficientArrayDot C P B q Z b a
  let Box := paperWordCoefficientBoxDot (ReserveScalarIndexDot N) (Fin m→ℝ) D K D K
  have hθ : θ∈Box := intrinsicContractedWordCoefficientArray_mem_dot C P B q Z b a D K hGeom
  have hArg (i : ReserveScalarIndexDot N) :
      paperStreetCoefficientArgumentDot N τ i p∈Ioo (-R) R :=
    abs_lt.mp (paperStreetCoefficientArgument_ballFour_dot τ R hτ hR p
      (closedBall_subset_ball (by norm_num : (3:ℝ)<4) hp) i)
  have hEq := intrinsicStreetActualPhysicalWordMatrix_eq_coeff_dot C P B q Z b a swap τ p
    (fun i=>(hSeries i _ (hArg i)).1) (fun i=>(hSeries i _ (hArg i)).2)
  let l := (paperStreetSlotEquivDot N).symm k
  have hEq' : paperStreetCoefficientFiniteColumnsDot m N swap τ θ p i l=
      intrinsicStreetActualPhysicalWordMatrixDot C P B q Z b a swap τ p i k := by
    have hh := congrArg (fun W : Matrix (Fin m) (Fin (paperStreetSlotCountDot N)) ℝ=>W i l) hEq
    simpa only [paperStreetFiniteSlotMatrixDot,Matrix.of_apply,l,Equiv.apply_symm_apply] using hh
  rw [←hEq']
  exact hBound θ hθ p hp i l

#print axioms intrinsicActualContractedWord_normalized_rightIncrement_dot
#print axioms intrinsicContractedWordCoefficientArray_mem_dot
#print axioms intrinsicStreetActualPhysicalWord_rightIncrement_dot
#print axioms intrinsicStreetActualPhysicalWordMatrix_eq_coeff_dot
#print axioms intrinsicStreetActualPhysicalWordMatrix_entry_box_dot
end Wigner.Supplement51.Parametric
