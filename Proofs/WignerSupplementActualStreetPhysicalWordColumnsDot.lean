module
public import WignerSupplementActualStreetReserveMotionAnalyticSpeedDot

@[expose] public section

/-! True reindexing from every original physical reserve scalar
axis to the fixed enlarged normalized coordinate cube. The
derivative direction includes the one common factor τ. This is
the precise derivative bridge between the actual sampled Gram
and the same literal analytic coefficient word columns. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Matrix Metric
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

def paperStreetDilatedScalarCoordinatesDot (N : ℕ) (τ : ℝ) :
    (Fin N→GeneralStreetBlockParamDot)→L[ℝ] (ReserveScalarIndexDot N→ℝ) :=
  τ • (reserveScalarCoordinatesDot N).toLinearMap.toContinuousLinearMap

theorem paperStreetDilatedScalarCoordinates_apply_dot (N : ℕ) (τ : ℝ) (p : Fin N→GeneralStreetBlockParamDot) :
    paperStreetDilatedScalarCoordinatesDot N τ p=τ • reserveScalarCoordinatesDot N p := rfl

theorem paperStreetDilatedScalarCoordinates_canonical_dot (N : ℕ) (τ : ℝ) (k : ReserveScalarIndexDot N) :
    paperStreetDilatedScalarCoordinatesDot N τ (canonicalReserveDirectionDot N k)=
      τ • (Pi.single k (1:ℝ) : ReserveScalarIndexDot N→ℝ) := by
  rw [paperStreetDilatedScalarCoordinates_apply_dot,canonicalReserveDirectionDot,LinearEquiv.apply_symm_apply]

theorem paperStreetDilatedScalarCoordinates_norm_cube_dot {N : ℕ} {τ : ℝ} (hτ : 0<τ)
    (p : Fin N→GeneralStreetBlockParamDot) (hp : p∈closedBall (0:Fin N→GeneralStreetBlockParamDot) 3) :
    ‖paperStreetDilatedScalarCoordinatesDot N τ p‖≤3*τ := by
  have hN : ‖p‖≤3 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hp
  apply (pi_norm_le_iff_of_nonneg (show 0≤3*τ by positivity)).mpr
  intro k
  rw [paperStreetDilatedScalarCoordinates_apply_dot,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hτ,
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((reserve_scalar_coordinate_abs_dot p k).trans hN) hτ.le).trans_eq
    (mul_comm τ 3)

theorem paperStreetDilatedScalarCoordinates_argument_dot {N : ℕ} {τ R : ℝ}
    (hτ : 0<τ) (hR : 3*τ<R) (p : Fin N→GeneralStreetBlockParamDot)
    (hp : p∈closedBall (0:Fin N→GeneralStreetBlockParamDot) 3) (k : ReserveScalarIndexDot N) :
    paperStreetDilatedScalarCoordinatesDot N τ p k∈Ioo (-R) R := by
  apply abs_lt.mp
  rw [←Real.norm_eq_abs]
  exact (norm_le_pi_norm (paperStreetDilatedScalarCoordinatesDot N τ p) k).trans_lt
    ((paperStreetDilatedScalarCoordinates_norm_cube_dot hτ p hp).trans_lt hR)

variable {d n N : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin n) ℝ G) (q : Mat d→ₗ[ℝ] G)

/-- Actual normalized right-log map in the original physical
parameter directions, not in unscaled normalized axes. -/
def paperStreetActualPhysicalWordColumnsDot (L : List (ReserveScalarIndexDot N))
    (Z : ReserveScalarIndexDot N→ℝ→Mat d) (τ : ℝ) (p : Fin N→GeneralStreetBlockParamDot) :
    (Fin N→GeneralStreetBlockParamDot)→L[ℝ] (Fin n→ℝ) :=
  (paperActualMatrixWordRightColumnsDot G b q L Z (paperStreetDilatedScalarCoordinatesDot N τ p)).comp
    (paperStreetDilatedScalarCoordinatesDot N τ)

def paperStreetActualPhysicalWordMatrixDot (L : List (ReserveScalarIndexDot N))
    (Z : ReserveScalarIndexDot N→ℝ→Mat d) (τ : ℝ) (p : Fin N→GeneralStreetBlockParamDot) :
    Matrix (Fin n) (ReserveScalarIndexDot N) ℝ :=
  Matrix.of (fun a k=>paperStreetActualPhysicalWordColumnsDot G b q L Z τ p
    (canonicalReserveDirectionDot N k) a)

theorem paperStreetActualPhysicalWordMatrix_column_dot (L : List (ReserveScalarIndexDot N))
    (Z : ReserveScalarIndexDot N→ℝ→Mat d) (τ : ℝ) (p : Fin N→GeneralStreetBlockParamDot)
    (k : ReserveScalarIndexDot N) :
    paperStreetActualPhysicalWordMatrixDot G b q L Z τ p *ᵥ Pi.single k 1=
      paperActualMatrixWordRightColumnsDot G b q L Z
        (paperStreetDilatedScalarCoordinatesDot N τ p) (τ • Pi.single k 1) := by
  rw [Matrix.mulVec_single_one]
  ext a
  simp only [paperStreetActualPhysicalWordMatrixDot,Matrix.col_apply,Matrix.of_apply,paperStreetActualPhysicalWordColumnsDot,
    ContinuousLinearMap.comp_apply,paperStreetDilatedScalarCoordinates_canonical_dot]

/-- Exact actual word derivative of the flattened normalized
word after its original physical coordinate dilation. The true
matrix right-log derivative is multiplication by the actual word;
in particular at an identity sample, its actual coordinates are
exactly the same normalized column vectors. -/
theorem paperStreetActualPhysicalWord_derivative_dot
    (hq : ∀ a : G,q (a:Mat d)=a)
    (L : List (ReserveScalarIndexDot N)) (Z : ReserveScalarIndexDot N→ℝ→Mat d)
    (τ : ℝ) (p : Fin N→GeneralStreetBlockParamDot)
    (hLocal : ∀ k∈L,
      let t := paperStreetDilatedScalarCoordinatesDot N τ p k
      AnalyticAt ℝ (Z k) t ∧ IsUnit (Z k t) ∧ paperMatrixRightBodyDot (Z k) t∈G ∧
        ∀ w∈G,Z k t*w*(Z k t)⁻¹∈G) :
    let F := fun x : Fin N→GeneralStreetBlockParamDot=>
      paperActualMatrixWordDot L Z (paperStreetDilatedScalarCoordinatesDot N τ x)
    AnalyticAt ℝ F p ∧ ∀ v : Fin N→GeneralStreetBlockParamDot,
      fderiv ℝ F p v=paperBasisAmbientEmbeddingDot G b
        (paperStreetActualPhysicalWordColumnsDot G b q L Z τ p v)*F p := by
  let C := paperStreetDilatedScalarCoordinatesDot N τ
  have hA := paperActualMatrixWord_analyticAt_dot L Z (C p) (fun k hk=>(hLocal k hk).1)
  refine ⟨hA.comp (C.analyticAt p),?_⟩
  intro v
  have hD := hA.differentiableAt.hasFDerivAt.comp p C.hasFDerivAt
  erw [hD.fderiv,ContinuousLinearMap.comp_apply,
    paperActualMatrixWord_fderiv_dot G b q hq L Z (C p) (C v)
      (fun k hk=>(hLocal k hk).1) (fun k hk=>(hLocal k hk).2.1)
      (fun k hk=>(hLocal k hk).2.2.1) (fun k hk=>(hLocal k hk).2.2.2)]
  rfl

theorem paperStreetActualPhysicalWord_identitySample_column_dot
    (hq : ∀ a : G,q (a:Mat d)=a)
    (L : List (ReserveScalarIndexDot N)) (Z : ReserveScalarIndexDot N→ℝ→Mat d)
    (τ : ℝ) (p : Fin N→GeneralStreetBlockParamDot)
    (hLocal : ∀ k∈L,
      let t := paperStreetDilatedScalarCoordinatesDot N τ p k
      AnalyticAt ℝ (Z k) t ∧ IsUnit (Z k t) ∧ paperMatrixRightBodyDot (Z k) t∈G ∧
        ∀ w∈G,Z k t*w*(Z k t)⁻¹∈G)
    (hOne : paperActualMatrixWordDot L Z (paperStreetDilatedScalarCoordinatesDot N τ p)=1)
    (v : Fin N→GeneralStreetBlockParamDot) :
    paperBasisAmbientCoordinateDot G b q
      (fderiv ℝ (fun x=>paperActualMatrixWordDot L Z (paperStreetDilatedScalarCoordinatesDot N τ x)) p v)=
      paperStreetActualPhysicalWordColumnsDot G b q L Z τ p v := by
  rw [(paperStreetActualPhysicalWord_derivative_dot G b q hq L Z τ p hLocal).2 v]
  simp only [hOne,Matrix.mul_one,
    paperBasisCoordinate_embedding_dot G b q hq]

#print axioms paperStreetDilatedScalarCoordinates_apply_dot
#print axioms paperStreetDilatedScalarCoordinates_canonical_dot
#print axioms paperStreetDilatedScalarCoordinates_norm_cube_dot
#print axioms paperStreetDilatedScalarCoordinates_argument_dot
#print axioms paperStreetActualPhysicalWordMatrix_column_dot
#print axioms paperStreetActualPhysicalWord_derivative_dot
#print axioms paperStreetActualPhysicalWord_identitySample_column_dot
end Flandrin.Graph
