module
public import WignerSupplementActualSameFramePureDataDot

@[expose] public section

/-! Literal actual pure curve Taylor coefficients and finite
sample remainder package. Both actual pure directions use
the exact same genuine selected scaled basis. The second
direction is the true square Y². No assumption about
independent formal arrays, ambient full rank, or a uniform
ambient norm of an inverse frame. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Set
open scoped Topology ContDiff BigOperators ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem ordinaryTaylorCoeff_eq_actual_series_diag_dot {f : ℝ→E}
    {p : FormalMultilinearSeries ℝ ℝ E} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r) (n : ℕ) :
    ordinaryTaylorCoeffDot f n=p n (fun _=>1) := by
  have h := hf.factorial_smul (1:ℝ) n
  change n.factorial • p n (fun _ => (1:ℝ)) = iteratedDeriv n f 0 at h
  unfold ordinaryTaylorCoeffDot
  rw [←h,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),one_smul]

/-- Exact coefficient scaling of the actual analytic germ. -/
theorem ordinaryTaylorCoeff_actual_scale_dot (f : ℝ→E) (hf : AnalyticAt ℝ f 0)
    (s : ℝ) (n : ℕ) :
    ordinaryTaylorCoeffDot (fun t => f (s*t)) n=s^n • ordinaryTaylorCoeffDot f n := by
  obtain ⟨p,r,h⟩ := hf
  let L : ℝ→L[ℝ] ℝ := s • ContinuousLinearMap.id ℝ ℝ
  have h₀ : HasFPowerSeriesOnBall f p (L 0) r := by simpa only [map_zero] using h
  have hs := h₀.compContinuousLinearMap (u:=L) (x:=0)
  have hL : (fun t : ℝ => f (s*t))=f ∘ L := by
    funext t
    rfl
  rw [hL,ordinaryTaylorCoeff_eq_actual_series_diag_dot hs n,ordinaryTaylorCoeff_eq_actual_series_diag_dot h n]
  change p n (fun _ : Fin n => s*1)=s^n • p n (fun _=>1)
  simp

#print axioms ordinaryTaylorCoeff_eq_actual_series_diag_dot
#print axioms ordinaryTaylorCoeff_actual_scale_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Filter Set NormedSpace
open scoped Matrix.Norms.Operator Topology ContDiff BigOperators
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

/-- Literal pure axis x: the actual symmetric body on y=0
is the actual radial left body of X. -/
theorem paperActualSymmetricMatrixBody_firstAxis_germ_dot {d : ℕ}
    (X Y : ℝ→Mat d) (hX : AnalyticAt ℝ X 0) (hY₀ : Y 0=1) :
    (fun x => paperActualSymmetricMatrixBodyDot X Y x 0) =ᶠ[𝓝 0] paperMatrixRadialBodyDot X := by
  filter_upwards [hX.eventually_analyticAt] with x hx
  have hinner : HasDerivAt (fun u : ℝ => u*x) x 1 := by
    simpa only [one_mul] using (hasDerivAt_id' (1:ℝ)).mul_const x
  have hd := hx.differentiableAt.hasDerivAt.scomp_of_eq 1 hinner (by simp : x=1*x)
  have he : deriv (fun u : ℝ => X (u*x)) 1=x • deriv X x := by
    simpa only [one_mul] using! hd.deriv
  simp only [paperActualSymmetricMatrixBodyDot,mul_zero,hY₀,Matrix.one_mul,Matrix.mul_one,
    he,paperMatrixRadialBodyDot,mul_smul_comm]

/-- Literal pure axis y: the actual symmetric body on x=0
is the radial left body of the true square curve Y². -/
theorem paperActualSymmetricMatrixBody_secondAxis_germ_dot {d : ℕ}
    (X Y : ℝ→Mat d) (hY : AnalyticAt ℝ Y 0) (hX₀ : X 0=1) :
    (fun y => paperActualSymmetricMatrixBodyDot X Y 0 y) =ᶠ[𝓝 0]
      paperMatrixRadialBodyDot (fun u => Y u*Y u) := by
  let Z := fun u => Y u*Y u
  have hZ : AnalyticAt ℝ Z 0 := hY.mul hY
  filter_upwards [hZ.eventually_analyticAt] with y hy
  have hinner : HasDerivAt (fun u : ℝ => u*y) y 1 := by
    simpa only [one_mul] using (hasDerivAt_id' (1:ℝ)).mul_const y
  have hd := hy.differentiableAt.hasDerivAt.scomp_of_eq 1 hinner (by simp : y=1*y)
  have he : deriv (fun u : ℝ => Z (u*y)) 1=y • deriv Z y := by
    simpa only [one_mul] using! hd.deriv
  simp only [paperActualSymmetricMatrixBodyDot,mul_zero,hX₀,Matrix.mul_one]
  change (Z y)⁻¹ * deriv (fun u : ℝ => Z (u*y)) 1 = y • ((Z y)⁻¹*deriv Z y)
  rw [he,mul_smul_comm]

theorem paperActualSymmetricMatrixBody_pureAxis_coeff_dot {d : ℕ}
    (X Y : ℝ→Mat d) (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0)
    (hX₀ : X 0=1) (hY₀ : Y 0=1) (n : ℕ) :
    ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y) n 0 =
        ordinaryTaylorCoeffDot (paperMatrixRadialBodyDot X) n ∧
    ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y) 0 n =
        ordinaryTaylorCoeffDot (paperMatrixRadialBodyDot (fun u=>Y u*Y u)) n := by
  simp only [ordinaryBivariateTaylorCoeffDot,ordinaryTaylorCoeff_zero_dot]
  exact ⟨ordinaryTaylorCoeff_congr_dot (paperActualSymmetricMatrixBody_firstAxis_germ_dot X Y hX hY₀) n,
    ordinaryTaylorCoeff_congr_dot (paperActualSymmetricMatrixBody_secondAxis_germ_dot X Y hY hX₀) n⟩

theorem paperMatrixRadialBody_scaled_germ_dot {d : ℕ} (Z : ℝ→Mat d)
    (hZ : AnalyticAt ℝ Z 0) (s : ℝ) :
    paperMatrixRadialBodyDot (fun u => Z (s*u)) =ᶠ[𝓝 0]
      (fun t => paperMatrixRadialBodyDot Z (s*t)) := by
  have hc : Continuous (fun t : ℝ => s*t) := continuous_const.mul continuous_id
  have ht : Tendsto (fun t : ℝ => s*t) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (hc.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually hZ.eventually_analyticAt] with t h
  change t • paperMatrixLeftBodyDot (fun u=>Z (s*u)) t=(s*t) • paperMatrixLeftBodyDot Z (s*t)
  rw [paperMatrixLeftBody_scaled_dot _ _ _ h.differentiableAt,smul_smul,mul_comm]

/-- Actual normalized ordinary Taylor coefficient of a scaled
radial curve is exactly the scaled original coefficient in
the actual basis (no formal scaling assumption). -/
theorem paperActualBasisRadial_scaled_coeff_dot {d m : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (Z : ℝ→Mat d) (hZ : AnalyticAt ℝ Z 0) (hZ₀ : Z 0=1) (s : ℝ) (n : ℕ) :
    ordinaryTaylorCoeffDot (paperActualBasisRadialDot G b q (fun t=>Z (s*t))) n =
      paperBasisAmbientCoordinateDot G b q (s^n • ordinaryTaylorCoeffDot (paperMatrixRadialBodyDot Z) n) := by
  let C := paperBasisAmbientCoordinateDot G b q
  have hRad := paperMatrixRadialBody_analytic_dot Z hZ hZ₀
  have hS : AnalyticAt ℝ (fun t : ℝ => s*t) 0 := analyticAt_const.mul analyticAt_id
  have hScaled : AnalyticAt ℝ (fun t=>paperMatrixRadialBodyDot Z (s*t)) 0 := by
    have hAt : AnalyticAt ℝ (paperMatrixRadialBodyDot Z) (s*0) := by simpa only [mul_zero] using hRad
    exact hAt.comp hS
  have he : paperActualBasisRadialDot G b q (fun t=>Z (s*t)) =ᶠ[𝓝 0]
      (fun t=>C (paperMatrixRadialBodyDot Z (s*t))) :=
    (paperMatrixRadialBody_scaled_germ_dot Z hZ s).mono fun t ht => congrArg C ht
  erw [ordinaryTaylorCoeff_congr_dot he n,ordinaryTaylorCoeff_clm_comp_dot C _ n hScaled.contDiffAt,
    ordinaryTaylorCoeff_actual_scale_dot _ hRad s n]
  rfl

/-- Both literal pure W coefficients in the selected common
coordinate frame, with the exact bidegree scale factors. -/
theorem paperActualSelectedPureCurve_radial_coeff_dot {d m : ℕ}
    (X Y : ℝ→Mat d) (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0)
    (hX₀ : X 0=1) (hY₀ : Y 0=1)
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (δ η : ℝ) (n : ℕ) :
    let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
    ordinaryTaylorCoeffDot (paperActualBasisRadialDot G b q
      (paperActualSelectedPureCurveDot X Y δ η true)) n =
      paperBasisAmbientCoordinateDot G b q (δ^n • W n 0) ∧
    ordinaryTaylorCoeffDot (paperActualBasisRadialDot G b q
      (paperActualSelectedPureCurveDot X Y δ η false)) n =
      paperBasisAmbientCoordinateDot G b q (η^n • W 0 n) := by
  have hAxis := paperActualSymmetricMatrixBody_pureAxis_coeff_dot X Y hX hY hX₀ hY₀ n
  constructor
  · rw [hAxis.1]
    exact paperActualBasisRadial_scaled_coeff_dot G b q X hX hX₀ δ n
  · rw [hAxis.2]
    exact paperActualBasisRadial_scaled_coeff_dot G b q (fun t=>Y t*Y t)
      (hY.mul hY) (by rw [hY₀,Matrix.one_mul]) η n

/-- Actual normalized pure radial and adjoint fields satisfy
the exact coefficient recurrence of the actual adjoint ODE. -/
theorem paperActualBasisPureData_formalAdjoint_dot {d m : ℕ} {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (hq : ∀ v : G,q (v:Mat d)=v) (Z : P→ℝ→Mat d) (I : Set ℝ) (hI : IsOpen I)
    (h₀ : (0:ℝ)∈I) (hData : PaperActualBasisPureDataDot G b q Z I) (p : P) :
    FormalRadialAdjointDot
      (forgetContinuousBracketDot (paperNormalizedBracketCLMDot (paperBasisAdOperatorDot (b p))))
      (ordinaryTaylorCoeffDot (paperActualBasisRadialDot G (b p) q (Z p)))
      (fun n => (ordinaryTaylorCoeffDot (paperActualBasisAdjointDot G (b p) q (Z p)) n).toLinearMap) := by
  let C := paperBasisAmbientCoordinateDot G (b p) q
  let J := paperNormalizedBracketCLMDot (paperBasisAdOperatorDot (b p))
  let L := paperActualBasisRadialDot G (b p) q (Z p)
  let A := paperActualBasisAdjointDot G (b p) q (Z p)
  have h := hData.localData p 0 h₀
  have hL : ContDiffAt ℝ ∞ L 0 :=
    ((C.analyticAt _).comp (paperMatrixRadialBody_analytic_dot (Z p) h.1 (hData.origin p))).contDiffAt
  have hA : ContDiffAt ℝ ∞ A 0 :=
    (paperActualBasisAdjoint_analyticAt_unit_dot G (b p) q (Z p) 0 h.1 h.2.1).contDiffAt
  have hL₀ : L 0=0 := by simp [L,paperActualBasisRadialDot,paperMatrixRadialBodyDot]
  have hA₀ : A 0=ContinuousLinearMap.id ℝ (Fin m→ℝ) :=
    paperActualBasisAdjoint_zero_dot G (b p) q hq (Z p) (hData.origin p)
  have hODE : (fun t=>t • deriv A t) =ᶠ[𝓝 0]
      (fun t=> -(J (L t)*A t)) := by
    filter_upwards [hI.mem_nhds h₀] with t ht
    have hl := hData.localData p t ht
    rw [show deriv A t = -(J (C (paperMatrixLeftBodyDot (Z p) t))*A t) from
      paperActualBasisAdjoint_deriv_dot G (b p) q hq (Z p) t hl.1 hl.2.1 hl.2.2
        (hData.preserve p t ht),smul_neg]
    change -(t • (J (C (paperMatrixLeftBodyDot (Z p) t))*A t)) =
      -(J (C (t • paperMatrixLeftBodyDot (Z p) t))*A t)
    rw [map_smul,map_smul,smul_mul_assoc]
  exact formalRadialAdjoint_of_actual_ode_dot J L A hL hA hL₀ hA₀ hODE

/-- Actual finite sample remainder for both the true radial
body and true normalized adjoint of the pure matrix family.
The order-independent sample radius is r, and one constant
per finite order works for all admissible frames and axes. -/
theorem paperActualBasisPureData_uniformRemainder_dot {d m : ℕ} {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (Z : P→ℝ→Mat d) (I : Set ℝ) (r : ℝ) (hr : 0<r)
    (hI : ∀ t : ℝ, |t|≤r → t∈I) (hData : PaperActualBasisPureDataDot G b q Z I) :
    ∀ N : ℕ, ∃ M : ℝ, 0≤M ∧ ∀ p t, |t|≤r →
      ‖paperActualBasisRadialDot G (b p) q (Z p) t -
        paperFiniteOrdinaryTaylorPolynomialDot (paperActualBasisRadialDot G (b p) q (Z p)) N t‖≤M*|t|^(N+1) ∧
      ‖paperActualBasisAdjointDot G (b p) q (Z p) t -
        paperFiniteOrdinaryTaylorPolynomialDot (paperActualBasisAdjointDot G (b p) q (Z p)) N t‖≤M*|t|^(N+1) := by
  let L := fun p => paperActualBasisRadialDot G (b p) q (Z p)
  let A := fun p => paperActualBasisAdjointDot G (b p) q (Z p)
  have hL (p : P) (t : ℝ) (ht : t∈I) : ContDiffAt ℝ ∞ (L p) t := by
    have h := hData.localData p t ht
    have hd := paperMatrixLeftBody_analyticAt_unit_dot (Z p) t h.1 h.2.1
    exact (((paperBasisAmbientCoordinateDot G (b p) q).analyticAt _).comp
      (analyticAt_id.smul hd)).contDiffAt
  have hA (p : P) (t : ℝ) (ht : t∈I) : ContDiffAt ℝ ∞ (A p) t :=
    (paperActualBasisAdjoint_analyticAt_unit_dot G (b p) q (Z p) t
      (hData.localData p t ht).1 (hData.localData p t ht).2.1).contDiffAt
  intro N
  obtain ⟨ML,hML,hL'⟩ := paperUniformFiniteTaylorRemainder_dot L I r hr hI hL hData.radialBound N
  obtain ⟨MA,hMA,hA'⟩ := paperUniformFiniteTaylorRemainder_dot A I r hr hI hA hData.adjointBound N
  refine ⟨ML+MA,add_nonneg hML hMA,?_⟩
  intro p t ht
  exact ⟨(hL' p t ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hMA) (pow_nonneg (abs_nonneg _) _)),
    (hA' p t ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hML) (pow_nonneg (abs_nonneg _) _))⟩

#print axioms paperActualSymmetricMatrixBody_firstAxis_germ_dot
#print axioms paperActualSymmetricMatrixBody_secondAxis_germ_dot
#print axioms paperActualSymmetricMatrixBody_pureAxis_coeff_dot
#print axioms paperMatrixRadialBody_scaled_germ_dot
#print axioms paperActualBasisRadial_scaled_coeff_dot
#print axioms paperActualSelectedPureCurve_radial_coeff_dot
#print axioms paperActualBasisPureData_formalAdjoint_dot
#print axioms paperActualBasisPureData_uniformRemainder_dot
end Flandrin.Graph
