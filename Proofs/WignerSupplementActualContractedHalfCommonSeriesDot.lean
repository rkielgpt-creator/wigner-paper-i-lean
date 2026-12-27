module
public import WignerSupplementActualStreetMatrixGeometryRealizeDot

@[expose] public section

/-! A common actual analytic interval for arbitrary contractions of
both true signed half curves in their already selected common
frames. The radius and geometric constants are fixed before the
physical small scale τ, the sample mesh, number of untouched
blocks, or any dyadic mask or profile. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Matrix Set Filter
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

def paperContractedSignedCurveDot {d : ℕ} (Z : ℝ→Mat d) (sign : Bool) (a : ℝ) : ℝ→Mat d :=
  fun t=>paperSignedPureCurveDot Z sign (a*t)

/-- Common true data for the contracted half-letter family.
Both finite normalized right fields have their actual ordinary
Taylor coefficients and their genuine series on the same
fixed analytic collar. -/
structure PaperActualContractedHalfCommonSeriesDot {d n : ℕ} {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin n) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (Z : P→ℝ→Mat d) (R M CA KA Cw Kw : ℝ) : Prop where
  radius_pos : 0<R
  leftBound_ge_one : 1≤M
  adjCoefficientConstant_nonneg : 0≤CA
  adjGeometricBase_ge_one : 1≤KA
  velCoefficientConstant_nonneg : 0≤Cw
  velGeometricBase_ge_one : 1≤Kw
  adjRadius : 2*R≤KA⁻¹
  velRadius : 2*R≤Kw⁻¹
  signedLeft : PaperSignedLeftAtomBoundDot G b q Z (Ioo (-R) R) M
  contractedLocal : ∀ p sign a,|a|≤1→∀ t∈Ioo (-R) R,
    let F := paperContractedSignedCurveDot (Z p) sign a
    AnalyticAt ℝ F t ∧ IsUnit (F t) ∧ paperMatrixRightBodyDot F t∈G ∧
      ∀ v∈G,F t*v*(F t)⁻¹∈G
  adjGeom : ∀ p sign a,|a|≤1→∀ k : ℕ,
    ‖ordinaryTaylorCoeffDot (fun t=>paperActualBasisRightAdjointDot G (b p) q
      (paperContractedSignedCurveDot (Z p) sign a t)) k‖≤CA*KA^k
  velGeom : ∀ p sign a,|a|≤1→∀ k : ℕ,
    ‖ordinaryTaylorCoeffDot (fun t=>paperBasisAmbientCoordinateDot G (b p) q
      (paperMatrixRightBodyDot (paperContractedSignedCurveDot (Z p) sign a) t)) k‖≤Cw*Kw^k
  adjSum : ∀ p sign a,|a|≤1→∀ t,|t|<2*R →
    let A := fun u=>paperActualBasisRightAdjointDot G (b p) q (paperContractedSignedCurveDot (Z p) sign a u)
    HasSum (fun k=>t^k • ordinaryTaylorCoeffDot A k) (A t)
  velSum : ∀ p sign a,|a|≤1→∀ t,|t|<2*R →
    let w := fun u=>paperBasisAmbientCoordinateDot G (b p) q
      (paperMatrixRightBodyDot (paperContractedSignedCurveDot (Z p) sign a) u)
    HasSum (fun k=>t^k • ordinaryTaylorCoeffDot w k) (w t)

theorem paperSignedLeftAtomBound_monoInterval_dot {d n : ℕ} {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin n) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (Z : P→ℝ→Mat d) (I J : Set ℝ) (hIJ : I⊆J) (M : ℝ)
    (h : PaperSignedLeftAtomBoundDot G b q Z J M) :
    PaperSignedLeftAtomBoundDot G b q Z I M :=
  ⟨fun p sign t ht=>h.localData p sign t (hIJ ht),
    fun p sign t ht=>h.preserve p sign t (hIJ ht),
    fun p sign t ht=>h.adjointBound p sign t (hIJ ht),
    fun p sign t ht=>h.leftBound p sign t (hIJ ht)⟩

/-- Uniform actual signed, contracted series from the same-frame
half data and its geometric radial coefficients. The pure Y² rank
family is not modified or replaced. -/
theorem paperActualHalfData_contracted_common_series_dot {d n : ℕ} {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin n) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (hq : ∀ a : G,q (a:Mat d)=a) (Z : P→ℝ→Mat d) (T : ℝ) (hT : 0<T)
    (hData : PaperActualBasisPureDataDot G b q Z (Ioo (-T) T))
    (B : ℝ) (hB : 0≤B) (hBr : ∀ p i j l, |(b p).equivFun ⁅b p i,b p j⁆ l|≤B)
    (hRad : paperUniformTaylorGeomBoundDot (fun p=>paperActualBasisRadialDot G (b p) q (Z p))) :
    ∃ R M CA KA Cw Kw : ℝ,R≤T/2 ∧ PaperActualContractedHalfCommonSeriesDot G b q Z R M CA KA Cw Kw := by
  have h₀ : (0:ℝ)∈Ioo (-T) T := by constructor <;> linarith
  obtain ⟨rL,M,hrL,hrLT,hM,hL⟩ := paperActualBasisHalfData_signedLeftBounds_dot G b q hq Z T hT hData
  obtain ⟨rR,hrR,hrRT,hRight⟩ := paperActualBasisPureData_signedAtoms_dot G b q hq Z T hT hData
  have hGeom := paperActualSignedAtoms_uniform_geometric_dot G b q hq Z (Ioo (-T) T) isOpen_Ioo
    h₀ hData B hB hBr hRad
  let S := P×Bool
  let bS := fun p : S=>b p.1
  let ZS := fun p : S=>paperSignedPureCurveDot (Z p.1) p.2
  let Q := S×(Icc (-1:ℝ) 1)
  let bQ := fun p : Q=>bS p.1
  let ZQ := fun p : Q=>paperContractedSignedCurveDot (Z p.1.1) p.1.2 (p.2:ℝ)
  have hRate (p : Q) : |(p.2:ℝ)|≤1 := abs_le.mpr p.2.property
  have hContract := paperActualSignedWordContracted_uniformGeom_dot G bS q ZS rR hrR
    hRight.localData hRight.rightBodyMem hRight.rightPreserve hGeom.2 hGeom.1
    (fun p : Q=>p.1) (fun p : Q=>(p.2:ℝ)) hRate
  let A := fun p : Q=>fun t=>paperActualBasisRightAdjointDot G (bQ p) q (ZQ p t)
  let w := fun p : Q=>fun t=>paperBasisAmbientCoordinateDot G (bQ p) q (paperMatrixRightBodyDot (ZQ p) t)
  have hAa (p : Q) (t : ℝ) (ht : t∈Ioo (-rR) rR) : AnalyticAt ℝ (A p) t :=
    (paperActualRightFields_analyticAt_dot G (bQ p) q (ZQ p) t
      (hContract.1 p t ht).1 (hContract.1 p t ht).2.1).2
  have hwa (p : Q) (t : ℝ) (ht : t∈Ioo (-rR) rR) : AnalyticAt ℝ (w p) t :=
    (paperActualRightFields_analyticAt_dot G (bQ p) q (ZQ p) t
      (hContract.1 p t ht).1 (hContract.1 p t ht).2.1).1
  obtain ⟨CA,KA,rA,hCA,hKA,hrA,hrAR,hrAK,hAC,hAS⟩ :=
    paperUniformActualTaylorSeries_common_interval_dot A rR hrR hAa hContract.2.1
  obtain ⟨Cw,Kw,rw,hCw,hKw,hrw,hrwR,hrwK,hwC,hwS⟩ :=
    paperUniformActualTaylorSeries_common_interval_dot w rR hrR hwa hContract.2.2
  let R := min rL (min rA rw)
  have hR : 0<R := lt_min hrL (lt_min hrA hrw)
  have hRL : R≤rL := min_le_left _ _
  have hRA : R≤rA := (min_le_right _ _).trans (min_le_left _ _)
  have hRw : R≤rw := (min_le_right _ _).trans (min_le_right _ _)
  have hRR : R≤rR := by linarith
  have hSub (t : ℝ) (ht : t∈Ioo (-R) R) : t∈Ioo (-rR) rR :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hLeft : PaperSignedLeftAtomBoundDot G b q Z (Ioo (-R) R) M :=
    paperSignedLeftAtomBound_monoInterval_dot G b q Z (Ioo (-R) R) (Ioo (-rL) rL)
      (fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩) M hL
  refine ⟨R,M,CA,KA,Cw,Kw,hRL.trans hrLT,?_⟩
  refine ⟨hR,hM,hCA,hKA,hCw,hKw,by linarith,by linarith,hLeft,?_,?_,?_,?_,?_⟩
  · intro p sign a ha t ht
    let e : Q := ((p,sign),⟨a,abs_le.mp ha⟩)
    exact hContract.1 e t (hSub t ht)
  · intro p sign a ha k
    let e : Q := ((p,sign),⟨a,abs_le.mp ha⟩)
    exact hAC e k
  · intro p sign a ha k
    let e : Q := ((p,sign),⟨a,abs_le.mp ha⟩)
    exact hwC e k
  · intro p sign a ha t ht
    let e : Q := ((p,sign),⟨a,abs_le.mp ha⟩)
    exact hAS e t (ht.trans_le (by linarith))
  · intro p sign a ha t ht
    let e : Q := ((p,sign),⟨a,abs_le.mp ha⟩)
    exact hwS e t (ht.trans_le (by linarith))

#print axioms paperSignedLeftAtomBound_monoInterval_dot
#print axioms paperActualHalfData_contracted_common_series_dot
end Flandrin.Graph
