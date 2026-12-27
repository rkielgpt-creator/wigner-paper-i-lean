module
public import WignerSupplementActualRadialAdjointCoefficientDot
public import WignerSupplementGeneralAnalyticComparisonDot
public import ShiftCayleyJet
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! Actual analytic matrix-curve differential identity for the
symmetric product, with the manuscript's original left radial
body convention. This discharges the local ODE and product-body
premises of the ordinary coefficient control for real symplectic
matrix curves (indeed any analytic invertible matrix curves).
It is not the general analytic singular-Radon estimate. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Filter NormedSpace Metric
open scoped Matrix.Norms.Operator Topology ContDiff
variable {d : ℕ}

/-- Use the topology and module instances induced by the given normed
space also when the space consists of matrices with the operator norm. -/
abbrev paperNormedEndDot (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E

/-- Continuous bilinear matrix commutator. -/
def paperMatrixAdDot (d : ℕ) : Mat d →L[ℝ] paperNormedEndDot (Mat d) :=
  ContinuousLinearMap.mul ℝ (Mat d) - (ContinuousLinearMap.mul ℝ (Mat d)).flip

theorem paperMatrixAd_apply_dot (X Y : Mat d) :
    paperMatrixAdDot d X Y = X*Y-Y*X := rfl

def paperMatrixRadialBodyDot (Z : ℝ → Mat d) (t : ℝ) : Mat d :=
  t • ((Z t)⁻¹ * deriv Z t)

def paperMatrixAdjointDot (Z : ℝ → Mat d) (t : ℝ) : paperNormedEndDot (Mat d) :=
  ContinuousLinearMap.mulLeftRight ℝ (Mat d) (Z t)⁻¹ (Z t)

theorem paperMatrixAdjoint_apply_dot (Z : ℝ → Mat d) (t : ℝ) (v : Mat d) :
    paperMatrixAdjointDot Z t v = (Z t)⁻¹ * v * Z t := rfl

theorem paperMatrixCurve_inverse_analytic_dot (Z : ℝ → Mat d)
    (hZ : AnalyticAt ℝ Z 0) (h₀ : Z 0 = 1) :
    AnalyticAt ℝ (fun t => (Z t)⁻¹) 0 := by
  have hunit : IsUnit (Z 0) := by rw [h₀]; exact isUnit_one
  have hi : AnalyticAt ℝ Ring.inverse (Z 0) := by
    simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜 := ℝ) hunit.unit)
  simpa only [Matrix.nonsing_inv_eq_ringInverse,Function.comp_def] using! hi.comp hZ

theorem paperMatrixRadialBody_analytic_dot (Z : ℝ → Mat d)
    (hZ : AnalyticAt ℝ Z 0) (h₀ : Z 0 = 1) :
    AnalyticAt ℝ (paperMatrixRadialBodyDot Z) 0 :=
  analyticAt_id.smul ((paperMatrixCurve_inverse_analytic_dot Z hZ h₀).mul hZ.deriv)

theorem paperMatrixAdjoint_analytic_dot (Z : ℝ → Mat d)
    (hZ : AnalyticAt ℝ Z 0) (h₀ : Z 0 = 1) :
    AnalyticAt ℝ (paperMatrixAdjointDot Z) 0 :=
  (ContinuousLinearMap.mulLeftRight ℝ (Mat d)).analyticAt_bilinear _ |>.comp₂
    (paperMatrixCurve_inverse_analytic_dot Z hZ h₀) hZ

theorem paperMatrixRadialBody_zero_dot (Z : ℝ → Mat d) :
    paperMatrixRadialBodyDot Z 0 = 0 := by simp [paperMatrixRadialBodyDot]

theorem paperMatrixAdjoint_zero_dot {Z : ℝ → Mat d} (h₀ : Z 0 = 1) :
    paperMatrixAdjointDot Z 0 = ContinuousLinearMap.id ℝ (Mat d) := by
  ext v i j
  simp [paperMatrixAdjoint_apply_dot,h₀]
  rfl

private theorem paperBilinear_hasDerivAt {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (M : A →L[ℝ] A →L[ℝ] B)
    {t : ℝ} {X Y : ℝ → A} {x y : A} (hx : HasDerivAt X x t) (hy : HasDerivAt Y y t) :
    HasDerivAt (fun u => M (X u) (Y u)) (M x (Y t) + M (X t) y) t := by
  have hl := M.hasFDerivAt.comp_hasDerivAt t hx
  exact hl.clm_apply hy

/-- Actual adjoint derivative at every nonsingular point of a
differentiable curve. No assumption on individual entries beyond
the stated genuine differentiability and unit condition. -/
theorem paperMatrixAdjoint_deriv_dot (Z : ℝ → Mat d) {t : ℝ}
    (hZ : DifferentiableAt ℝ Z t) (hU : IsUnit (Z t)) :
    deriv (paperMatrixAdjointDot Z) t =
      -(paperMatrixAdDot d ((Z t)⁻¹ * deriv Z t) * paperMatrixAdjointDot Z t) := by
  have hInv := inv_deriv hZ.hasDerivAt hU
  have hDeriv := paperBilinear_hasDerivAt (B := paperNormedEndDot (Mat d))
    (ContinuousLinearMap.mulLeftRight ℝ (Mat d)) hInv hZ.hasDerivAt
  have he : deriv (paperMatrixAdjointDot Z) t =
      ContinuousLinearMap.mulLeftRight ℝ (Mat d) (-((Z t)⁻¹ * deriv Z t * (Z t)⁻¹)) (Z t) +
      ContinuousLinearMap.mulLeftRight ℝ (Mat d) (Z t)⁻¹ (deriv Z t) := hDeriv.deriv
  rw [he]
  ext v i j
  have hh (v : Mat d) :
      ContinuousLinearMap.mulLeftRight ℝ (Mat d) (-((Z t)⁻¹ * deriv Z t * (Z t)⁻¹)) (Z t) v +
      ContinuousLinearMap.mulLeftRight ℝ (Mat d) (Z t)⁻¹ (deriv Z t) v =
      -(paperMatrixAdDot d ((Z t)⁻¹ * deriv Z t) * paperMatrixAdjointDot Z t) v := by
    change (-((Z t)⁻¹ * deriv Z t * (Z t)⁻¹)) * v * Z t +
        (Z t)⁻¹ * v * deriv Z t =
      -(((Z t)⁻¹ * deriv Z t) * ((Z t)⁻¹ * v * Z t) -
        ((Z t)⁻¹ * v * Z t) * ((Z t)⁻¹ * deriv Z t))
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hU
    have hc : ((Z t)⁻¹ * v * Z t) * ((Z t)⁻¹ * deriv Z t) =
        (Z t)⁻¹ * v * deriv Z t := by
      calc
        _ = ((Z t)⁻¹ * v) * (Z t * (Z t)⁻¹) * deriv Z t := by noncomm_ring
        _ = _ := by rw [Matrix.mul_nonsing_inv _ hdet,Matrix.mul_one]
    rw [hc]
    noncomm_ring
  exact congrArg (fun m : Mat d => m i j) (hh v)

/-- Literal local radial ODE for the matrix adjoint. -/
theorem paperMatrixAdjoint_radial_ode_dot (Z : ℝ → Mat d)
    (hZ : AnalyticAt ℝ Z 0) (h₀ : Z 0 = 1) :
    (fun t => t • deriv (paperMatrixAdjointDot Z) t) =ᶠ[𝓝 (0:ℝ)]
      (fun t => -(paperMatrixAdDot d (paperMatrixRadialBodyDot Z t) * paperMatrixAdjointDot Z t)) := by
  have h1 : ContDiffAt ℝ 1 Z 0 := hZ.contDiffAt
  have hU : ∀ᶠ t in 𝓝 (0:ℝ), IsUnit (Z t) :=
    hZ.continuousAt.eventually (Units.isOpen.eventually_mem (show IsUnit (Z 0) by rw [h₀]; exact isUnit_one))
  filter_upwards [h1.eventually (by simp),hU] with t ht hu
  rw [paperMatrixAdjoint_deriv_dot Z (ht.differentiableAt (by norm_num)) hu,
    paperMatrixRadialBodyDot,map_smul,smul_mul_assoc,smul_neg]

/-- Derivative along the true radial ray through the two coordinates. -/
def paperActualSymmetricMatrixBodyDot (X Y : ℝ → Mat d) (x y : ℝ) : Mat d :=
  (Y y * X x * Y y)⁻¹ * deriv (fun t : ℝ => Y (t*y)*X (t*x)*Y (t*y)) 1

/-- Exact left-body product formula for Y X Y, evaluated at actual
coordinates with nonsingular matrices, before Taylor expansion. -/
theorem paperActualSymmetricMatrixBody_eq_dot (X Y : ℝ → Mat d) (x y : ℝ)
    (hx : DifferentiableAt ℝ X x) (hy : DifferentiableAt ℝ Y y)
    (hXu : IsUnit (X x)) (hYu : IsUnit (Y y)) :
    paperActualSymmetricMatrixBodyDot X Y x y =
      actualSymmetricRadialBodyDot (paperMatrixRadialBodyDot X) (paperMatrixRadialBodyDot Y)
        (paperMatrixAdjointDot X) (paperMatrixAdjointDot Y) x y := by
  have hX : HasDerivAt (fun t : ℝ => X (t*x)) (x • deriv X x) 1 := by
    simpa only [one_mul,Function.comp_def] using! hx.hasDerivAt.scomp_of_eq 1 ((hasDerivAt_id' 1).mul_const x) (by simp : x=1*x)
  have hY : HasDerivAt (fun t : ℝ => Y (t*y)) (y • deriv Y y) 1 := by
    simpa only [one_mul,Function.comp_def] using! hy.hasDerivAt.scomp_of_eq 1 ((hasDerivAt_id' 1).mul_const y) (by simp : y=1*y)
  have hprod := (hY.fun_mul hX).fun_mul hY
  unfold paperActualSymmetricMatrixBodyDot actualSymmetricRadialBodyDot
  erw [hprod.deriv]
  simp only [one_mul,paperMatrixAdjoint_apply_dot,paperMatrixRadialBodyDot,Matrix.mul_inv_rev]
  let X₀ := X x
  let Y₀ := Y y
  let x' := x • deriv X x
  let y' := y • deriv Y y
  have hXdet := (Matrix.isUnit_iff_isUnit_det _).mp hXu
  have hYdet := (Matrix.isUnit_iff_isUnit_det _).mp hYu
  have hXX : X₀⁻¹ * X₀ = 1 := Matrix.nonsing_inv_mul _ hXdet
  have hYY : Y₀⁻¹ * Y₀ = 1 := Matrix.nonsing_inv_mul _ hYdet
  have hXb : x • (X₀⁻¹ * deriv X x) = X₀⁻¹*x' := by
    dsimp only [x']
    rw [mul_smul_comm]
  have hYb : y • (Y₀⁻¹ * deriv Y y) = Y₀⁻¹*y' := by
    dsimp only [y']
    rw [mul_smul_comm]
  change (Y₀⁻¹ * (X₀⁻¹ * Y₀⁻¹)) * ((y'*X₀+Y₀*x')*Y₀+Y₀*X₀*y') =
    Y₀⁻¹ * (X₀⁻¹ * (y • (Y₀⁻¹ * deriv Y y)) * X₀) * Y₀ +
    Y₀⁻¹ * (x • (X₀⁻¹ * deriv X x))*Y₀ + y • (Y₀⁻¹ * deriv Y y)
  rw [hXb,hYb]
  calc
    _ = Y₀⁻¹*X₀⁻¹*Y₀⁻¹*y'*X₀*Y₀ +
        Y₀⁻¹*X₀⁻¹*(Y₀⁻¹*Y₀)*x'*Y₀ +
        Y₀⁻¹*X₀⁻¹*(Y₀⁻¹*Y₀)*X₀*y' := by noncomm_ring
    _ = _ := by
      simp only [hYY,Matrix.mul_one]
      have hc : Y₀⁻¹*X₀⁻¹*X₀*y' = Y₀⁻¹*y' := by
        calc
          _ = Y₀⁻¹*(X₀⁻¹*X₀)*y' := by noncomm_ring
          _ = _ := by rw [hXX,Matrix.mul_one]
      rw [hc]
      noncomm_ring

/-- Genuine eventual equality of the actual symmetric matrix body
to the product of the two adjoint/body curves. -/
theorem paperActualSymmetricMatrixBody_eventually_eq_dot (X Y : ℝ → Mat d)
    (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0) (hX₀ : X 0 = 1) (hY₀ : Y 0 = 1) :
    Function.uncurry (paperActualSymmetricMatrixBodyDot X Y) =ᶠ[𝓝 (0:ℝ × ℝ)]
      Function.uncurry (actualSymmetricRadialBodyDot (paperMatrixRadialBodyDot X)
        (paperMatrixRadialBodyDot Y) (paperMatrixAdjointDot X) (paperMatrixAdjointDot Y)) := by
  have hx : ContDiffAt ℝ 1 X 0 := hX.contDiffAt
  have hy : ContDiffAt ℝ 1 Y 0 := hY.contDiffAt
  have hXu : ∀ᶠ x in 𝓝 0, IsUnit (X x) :=
    hX.continuousAt.eventually (Units.isOpen.eventually_mem (show IsUnit (X 0) by rw [hX₀]; exact isUnit_one))
  have hYu : ∀ᶠ y in 𝓝 0, IsUnit (Y y) :=
    hY.continuousAt.eventually (Units.isOpen.eventually_mem (show IsUnit (Y 0) by rw [hY₀]; exact isUnit_one))
  have hf : Tendsto Prod.fst (𝓝 (0:ℝ × ℝ)) (𝓝 (0:ℝ)) := continuous_fst.tendsto 0
  have hg : Tendsto Prod.snd (𝓝 (0:ℝ × ℝ)) (𝓝 (0:ℝ)) := continuous_snd.tendsto 0
  filter_upwards [hf.eventually (hx.eventually (by simp)),hg.eventually (hy.eventually (by simp)),
    hf.eventually hXu,hg.eventually hYu] with p hxp hyp hxu hyu
  exact paperActualSymmetricMatrixBody_eq_dot X Y p.1 p.2
    (hxp.differentiableAt (by norm_num)) (hyp.differentiableAt (by norm_num)) hxu hyu

theorem paperOrdinaryBivariateTaylorCoeff_congr_dot {F G : ℝ → ℝ → Mat d}
    (h : Function.uncurry F =ᶠ[𝓝 (0:ℝ × ℝ)] Function.uncurry G) (i j : ℕ) :
    ordinaryBivariateTaylorCoeffDot F i j = ordinaryBivariateTaylorCoeffDot G i j := by
  obtain ⟨R,hR,he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  apply ordinaryTaylorCoeff_congr_dot _ j
  filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) hR] with y hy
  apply ordinaryTaylorCoeff_congr_dot _ i
  filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) hR] with x hx
  apply he (x := (x,y))
  rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff]
  exact ⟨Metric.mem_closedBall.mp hx,Metric.mem_closedBall.mp hy⟩

/-- Actual analytic matrix symmetric product has exact pure
bigraded bracket control. The proof uses the actual radial body,
not an assumed comparison of formal Lie series. This is a
concrete prerequisite of the scalar singular-Radon theorem;
it does not assert the L² theorem itself. -/
theorem paperActualSymmetricMatrixBody_bigraded_control_dot (X Y : ℝ → Mat d)
    (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0) (hX₀ : X 0 = 1) (hY₀ : Y 0 = 1)
    (i j : ℕ) :
    let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
    W i j ∈ pureBracketGradeDot (forgetContinuousBracketDot (paperMatrixAdDot d))
      (fun n => W n 0) (fun n => W 0 n) (i,j) := by
  have he : ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y) =
      ordinaryBivariateTaylorCoeffDot (actualSymmetricRadialBodyDot (paperMatrixRadialBodyDot X)
        (paperMatrixRadialBodyDot Y) (paperMatrixAdjointDot X) (paperMatrixAdjointDot Y)) := by
    funext i j
    exact paperOrdinaryBivariateTaylorCoeff_congr_dot
      (paperActualSymmetricMatrixBody_eventually_eq_dot X Y hX hY hX₀ hY₀) i j
  dsimp only
  rw [he]
  exact actualSymmetricRadialBody_pure_bracket_control_dot (paperMatrixAdDot d) _ _ _ _
    (paperMatrixRadialBody_analytic_dot X hX hX₀).contDiffAt
    (paperMatrixRadialBody_analytic_dot Y hY hY₀).contDiffAt
    (paperMatrixAdjoint_analytic_dot X hX hX₀).contDiffAt
    (paperMatrixAdjoint_analytic_dot Y hY hY₀).contDiffAt
    (paperMatrixRadialBody_zero_dot X) (paperMatrixRadialBody_zero_dot Y)
    (paperMatrixAdjoint_zero_dot hX₀) (paperMatrixAdjoint_zero_dot hY₀)
    (paperMatrixAdjoint_radial_ode_dot X hX hX₀) (paperMatrixAdjoint_radial_ode_dot Y hY hY₀) i j

#print axioms paperMatrixCurve_inverse_analytic_dot
#print axioms paperMatrixRadialBody_analytic_dot
#print axioms paperMatrixAdjoint_analytic_dot
#print axioms paperMatrixAdjoint_deriv_dot
#print axioms paperMatrixAdjoint_radial_ode_dot
#print axioms paperActualSymmetricMatrixBody_eq_dot
#print axioms paperActualSymmetricMatrixBody_eventually_eq_dot
#print axioms paperOrdinaryBivariateTaylorCoeff_congr_dot
#print axioms paperActualSymmetricMatrixBody_bigraded_control_dot
end Flandrin.Graph
