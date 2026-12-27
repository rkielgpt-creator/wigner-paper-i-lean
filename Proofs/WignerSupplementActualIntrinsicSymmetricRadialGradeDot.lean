module
public import WignerSupplementActualIntrinsicCurveRadialAdjointDot
public import WignerSupplementActualRadialAdjointCoefficientDot

@[expose] public section

/-! The actual arbitrary abstract two-parameter symmetric
product in the true local analytic chart. Its radial body is
the derivative of the literal ordered group increment, not a
formal expression. The actual product-increment law gives
A_Y A_X L_Y + A_Y L_X + L_Y near the origin. The existing
checked formal recurrence and actual Taylor extraction then
give all literal mixed bidegree coefficients and the genuine
half-Y control from the actual second-axis Y² body. No
faithful linear representation, ambient rank, or assumed
coefficient recursion occurs. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot Filter Set
open scoped Topology ContDiff

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- The literal radial left increment of an actual single curve,
defined by its actual ordinary derivative, even before its local
analyticity is proved. -/
def intrinsicActualCurveRadialIncrementBodyDot (X : ℝ→G) (t : ℝ) : E :=
  deriv (fun s : ℝ=>C.chart ((X t)⁻¹*X (t*(1+s)))) 0

theorem intrinsicActualCurveRadialIncrementBody_near_eq_dot (X : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) :
    intrinsicActualCurveRadialIncrementBodyDot C X =ᶠ[𝓝 (0:ℝ)]
      intrinsicCurveRadialBodyDot C X :=
  (intrinsicCurve_radialIncrement_near_dot C X hX).mono fun _ ht=>ht.deriv

/-- The actual symmetric product radial derivative in its true
group chart. The parameter multiplies both physical variables,
and the order and all inverse factors are literal. -/
def intrinsicActualSymmetricRadialBodyDot (X Y : ℝ→G) (x y : ℝ) : E :=
  deriv (fun s : ℝ=>C.chart ((Y y*X x*Y y)⁻¹*
    (Y (y*(1+s))*X (x*(1+s))*Y (y*(1+s))))) 0

/-- True ordered group product derivative at a fixed actual
pair of parameters. The axioms of an actual group and the
already proved intrinsic local increment calculus, not a
formal body formula, produce its three exact terms. -/
theorem intrinsicActualSymmetricRadialBody_formula_dot (X Y : ℝ→G)
    (hX : Continuous X) (hY : Continuous Y) (x y : ℝ)
    (hx : HasDerivAt (fun s : ℝ=>C.chart ((X x)⁻¹*X (x*(1+s))))
      (intrinsicCurveRadialBodyDot C X x) 0)
    (hy : HasDerivAt (fun s : ℝ=>C.chart ((Y y)⁻¹*Y (y*(1+s))))
      (intrinsicCurveRadialBodyDot C Y y) 0)
    (hcx : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (X x)⁻¹) 0)
    (hcy : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (Y y)⁻¹) 0) :
    intrinsicActualSymmetricRadialBodyDot C X Y x y=
      actualSymmetricRadialBodyDot
        (intrinsicCurveRadialBodyDot C X) (intrinsicCurveRadialBodyDot C Y)
        (intrinsicCurveInverseAdjointDot C X) (intrinsicCurveInverseAdjointDot C Y) x y := by
  let a := fun s : ℝ=>Y (y*(1+s))
  let b := fun s : ℝ=>X (x*(1+s))
  let u := intrinsicCurveRadialBodyDot C Y y
  let v := intrinsicCurveRadialBodyDot C X x
  have ha : Continuous a := hY.comp (continuous_const.mul (continuous_const.add continuous_id))
  have hb : Continuous b := hX.comp (continuous_const.mul (continuous_const.add continuous_id))
  have hA : HasDerivAt (fun s : ℝ=>C.chart ((a 0)⁻¹*a (0+s))) u 0 := by
    simpa only [a,u,add_zero,mul_one,zero_add] using hy
  have hB : HasDerivAt (fun s : ℝ=>C.chart ((b 0)⁻¹*b (0+s))) v 0 := by
    simpa only [b,v,add_zero,mul_one,zero_add] using hx
  have hCA : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (a 0)⁻¹) 0 := by
    simpa only [a,add_zero,mul_one] using hcy
  have hCB : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (b 0)⁻¹) 0 := by
    simpa only [b,add_zero,mul_one] using hcx
  have hAB := oneParamActualProduct_leftIncrement_hasDerivAt_dot C a b 0 u v
    ha.continuousAt hb.continuousAt hCB hA hB
  have hABC := oneParamActualProduct_leftIncrement_hasDerivAt_dot C (fun s=>a s*b s) a 0
    (oneParamActualGroupAdDot C (b 0)⁻¹ u+v) u
    (ha.mul hb).continuousAt ha.continuousAt hCA hAB hA
  simpa only [intrinsicActualSymmetricRadialBodyDot,actualSymmetricRadialBodyDot,a,b,u,v,
    zero_add,add_zero,mul_one,map_add,intrinsicCurveInverseAdjointDot] using hABC.deriv

/-- The actual symmetric-body formula holds on a genuine
two-coordinate neighborhood. The actual one-axis derivative
and adjoint guards are consumed before the product rule. -/
theorem intrinsicActualSymmetricRadialBody_formula_near_dot (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    (fun p : ℝ×ℝ=>intrinsicActualSymmetricRadialBodyDot C X Y p.1 p.2) =ᶠ[𝓝 (0:ℝ×ℝ)]
      (fun p=>actualSymmetricRadialBodyDot
        (intrinsicCurveRadialBodyDot C X) (intrinsicCurveRadialBodyDot C Y)
        (intrinsicCurveInverseAdjointDot C X) (intrinsicCurveInverseAdjointDot C Y) p.1 p.2) := by
  let DX := intrinsicCurve_radialAdjointData_dot C X hX
  let DY := intrinsicCurve_radialAdjointData_dot C Y hY
  have hF : Tendsto (Prod.fst : ℝ×ℝ→ℝ) (𝓝 (0:ℝ×ℝ)) (𝓝 (0:ℝ)) :=
    continuous_fst.continuousAt.tendsto
  have hS : Tendsto (Prod.snd : ℝ×ℝ→ℝ) (𝓝 (0:ℝ×ℝ)) (𝓝 (0:ℝ)) :=
    continuous_snd.continuousAt.tendsto
  filter_upwards [hF.eventually DX.actualRadialIncrement,hS.eventually DY.actualRadialIncrement,
    hF.eventually DX.actualConjugationInverse,hS.eventually DY.actualConjugationInverse]
    with p hx hy hcx hcy
  exact intrinsicActualSymmetricRadialBody_formula_dot C X Y hX.continuous hY.continuous
    p.1 p.2 hx hy hcx hcy

/-- Joint actual analytic body, by the already proved true germ
identity and actual analytic continuous-linear application.
No mixed body regularity is silently assumed. -/
theorem intrinsicActualSymmetricRadialBody_analytic_dot (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    AnalyticAt ℝ (fun p : ℝ×ℝ=>intrinsicActualSymmetricRadialBodyDot C X Y p.1 p.2) 0 := by
  let DX := intrinsicCurve_radialAdjointData_dot C X hX
  let DY := intrinsicCurve_radialAdjointData_dot C Y hY
  let : IsBoundedSMul (E→L[ℝ]E) E :=
    IsBoundedSMul.of_norm_smul_le (fun A v=>A.le_opNorm v)
  let : IsScalarTower ℝ (E→L[ℝ]E) E := ⟨fun _ _ _=>rfl⟩
  have hLX : AnalyticAt ℝ (fun p : ℝ×ℝ=>intrinsicCurveRadialBodyDot C X p.1) 0 :=
    DX.radialAnalytic.comp (f:=fun z : ℝ×ℝ => z.1) (x:=0) analyticAt_fst
  have hLY : AnalyticAt ℝ (fun p : ℝ×ℝ=>intrinsicCurveRadialBodyDot C Y p.2) 0 :=
    DY.radialAnalytic.comp (f:=fun z : ℝ×ℝ => z.2) (x:=0) analyticAt_snd
  have hAX : AnalyticAt ℝ (fun p : ℝ×ℝ=>intrinsicCurveInverseAdjointDot C X p.1) 0 :=
    DX.inverseAdjointAnalytic.comp (f:=fun z : ℝ×ℝ => z.1) (x:=0) analyticAt_fst
  have hAY : AnalyticAt ℝ (fun p : ℝ×ℝ=>intrinsicCurveInverseAdjointDot C Y p.2) 0 :=
    DY.inverseAdjointAnalytic.comp (f:=fun z : ℝ×ℝ => z.2) (x:=0) analyticAt_snd
  have hA : AnalyticAt ℝ (fun p : ℝ×ℝ=>actualSymmetricRadialBodyDot
        (intrinsicCurveRadialBodyDot C X) (intrinsicCurveRadialBodyDot C Y)
        (intrinsicCurveInverseAdjointDot C X) (intrinsicCurveInverseAdjointDot C Y) p.1 p.2) 0 :=
    ((hAY.smul (hAX.smul hLY)).add (hAY.smul hLX)).add hLY
  exact hA.congr (intrinsicActualSymmetricRadialBody_formula_near_dot C X Y hX hY).symm

/-- Exact ordinary bivariate coefficients of the actual
group radial body. The two actual local one-axis neighborhoods
give the iterated germ equality directly, in the x-then-y
ordinary coefficient order used in the formal recurrence. -/
theorem intrinsicActualSymmetricRadialBody_coeff_formula_dot (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) (i j : ℕ) :
    ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y) i j=
      ordinaryBivariateTaylorCoeffDot (actualSymmetricRadialBodyDot
        (intrinsicCurveRadialBodyDot C X) (intrinsicCurveRadialBodyDot C Y)
        (intrinsicCurveInverseAdjointDot C X) (intrinsicCurveInverseAdjointDot C Y)) i j := by
  let DX := intrinsicCurve_radialAdjointData_dot C X hX
  let DY := intrinsicCurve_radialAdjointData_dot C Y hY
  unfold ordinaryBivariateTaylorCoeffDot
  apply ordinaryTaylorCoeff_congr_dot
  filter_upwards [DY.actualRadialIncrement,DY.actualConjugationInverse] with y hy hcy
  apply ordinaryTaylorCoeff_congr_dot
  filter_upwards [DX.actualRadialIncrement,DX.actualConjugationInverse] with x hx hcx
  exact intrinsicActualSymmetricRadialBody_formula_dot C X Y hX.continuous hY.continuous
    x y hx hy hcx hcy

/-- The two pure axes of the actual symmetric increment are
the actual X curve and the actual Y² curve, respectively.
These identities are pointwise, with no half-curve substitution
and no use of a matrix model. -/
theorem intrinsicActualSymmetricRadialBody_first_axis_dot (X Y : ℝ→G)
    (hY₀ : Y 0=1) (x : ℝ) :
    intrinsicActualSymmetricRadialBodyDot C X Y x 0=
      intrinsicActualCurveRadialIncrementBodyDot C X x := by
  simp only [intrinsicActualSymmetricRadialBodyDot,intrinsicActualCurveRadialIncrementBodyDot,
    hY₀,zero_mul,one_mul,mul_one]

theorem intrinsicActualSymmetricRadialBody_second_axis_dot (X Y : ℝ→G)
    (hX₀ : X 0=1) (y : ℝ) :
    intrinsicActualSymmetricRadialBodyDot C X Y 0 y=
      intrinsicActualCurveRadialIncrementBodyDot C (fun t=>Y t*Y t) y := by
  simp only [intrinsicActualSymmetricRadialBodyDot,intrinsicActualCurveRadialIncrementBodyDot,
    hX₀,zero_mul,mul_one]

theorem intrinsicActualSymmetricRadialBody_pure_coeffs_dot (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) (n : ℕ) :
    ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y) n 0=
      ordinaryTaylorCoeffDot (intrinsicActualCurveRadialIncrementBodyDot C X) n ∧
    ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y) 0 n=
      ordinaryTaylorCoeffDot (intrinsicActualCurveRadialIncrementBodyDot C (fun t=>Y t*Y t)) n := by
  have hFirst : (fun x=>intrinsicActualSymmetricRadialBodyDot C X Y x 0)=
      intrinsicActualCurveRadialIncrementBodyDot C X :=
    funext fun x=>intrinsicActualSymmetricRadialBody_first_axis_dot C X Y hY.identity x
  have hSecond : (fun y=>intrinsicActualSymmetricRadialBodyDot C X Y 0 y)=
      intrinsicActualCurveRadialIncrementBodyDot C (fun t=>Y t*Y t) :=
    funext fun y=>intrinsicActualSymmetricRadialBody_second_axis_dot C X Y hX.identity y
  refine ⟨?_,?_⟩
  · rw [ordinaryBivariateTaylorCoeffDot,ordinaryTaylorCoeff_zero_dot,hFirst]
  · simp only [ordinaryBivariateTaylorCoeffDot,ordinaryTaylorCoeff_zero_dot,hSecond]

/-- Extract the exact formal radial adjoint coefficient object
from actual intrinsic differential identities, using the
existing generic checked Taylor extraction. -/
theorem intrinsicCurve_formalRadialAdjoint_dot (X : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) :
    FormalRadialAdjointDot (forgetContinuousBracketDot (oneParamActualChartBracketDot C))
      (ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C X))
      (fun n=>(ordinaryTaylorCoeffDot (intrinsicCurveInverseAdjointDot C X) n).toLinearMap) := by
  let D := intrinsicCurve_radialAdjointData_dot C X hX
  exact formalRadialAdjoint_of_actual_ode_dot (oneParamActualChartBracketDot C)
    (intrinsicCurveRadialBodyDot C X) (intrinsicCurveInverseAdjointDot C X)
    D.radialAnalytic.contDiffAt D.inverseAdjointAnalytic.contDiffAt D.radialZero
    D.inverseAdjointOne D.radialODE

/-- Main intrinsic bidegree endpoint: every actual mixed
coefficient of the literal symmetric group radial body is in
the pure grade of the actual X and actual Y² coefficients.
The proof invokes the prior general formal recurrence with
the now genuinely derived local analytic inverse-adjoint
equations. -/
theorem intrinsicActualSymmetricRadialBody_pure_bracket_grade_dot (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) (i j : ℕ) :
    let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
    W i j∈pureBracketGradeDot (forgetContinuousBracketDot (oneParamActualChartBracketDot C))
      (fun n=>W n 0) (fun n=>W 0 n) (i,j) := by
  let DX := intrinsicCurve_radialAdjointData_dot C X hX
  let DY := intrinsicCurve_radialAdjointData_dot C Y hY
  have h := actualSymmetricRadialBody_pure_bracket_control_dot (oneParamActualChartBracketDot C)
    (intrinsicCurveRadialBodyDot C X) (intrinsicCurveRadialBodyDot C Y)
    (intrinsicCurveInverseAdjointDot C X) (intrinsicCurveInverseAdjointDot C Y)
    DX.radialAnalytic.contDiffAt DY.radialAnalytic.contDiffAt
    DX.inverseAdjointAnalytic.contDiffAt DY.inverseAdjointAnalytic.contDiffAt
    DX.radialZero DY.radialZero DX.inverseAdjointOne DY.inverseAdjointOne DX.radialODE DY.radialODE i j
  have he : ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)=
      ordinaryBivariateTaylorCoeffDot (actualSymmetricRadialBodyDot
        (intrinsicCurveRadialBodyDot C X) (intrinsicCurveRadialBodyDot C Y)
        (intrinsicCurveInverseAdjointDot C X) (intrinsicCurveInverseAdjointDot C Y)) := by
    funext a b
    exact intrinsicActualSymmetricRadialBody_coeff_formula_dot C X Y hX hY a b
  dsimp only at h ⊢
  rw [he]
  exact h

/-- The actual half-Y radial coefficients and inverse adjoint
coefficient action have the exact second-axis degrees in the
actual pure grade. In particular Y is not independently
declared a pure generator: the checked triangular recurrence
recovers its coefficients from the genuine Y² axis. -/
theorem intrinsicActualSymmetricRadialBody_half_second_grade_dot (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
    let Grade := pureBracketGradeDot (forgetContinuousBracketDot (oneParamActualChartBracketDot C))
      (fun n=>W n 0) (fun n=>W 0 n)
    ∀ n : ℕ,ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C Y) n∈Grade (0,n) ∧
      ∀ i j : ℕ,∀ v : E,v∈Grade (i,j) →
        ordinaryTaylorCoeffDot (intrinsicCurveInverseAdjointDot C Y) n v∈Grade (i,j+n) := by
  let B := forgetContinuousBracketDot (oneParamActualChartBracketDot C)
  let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
  let Grade := pureBracketGradeDot B (fun n=>W n 0) (fun n=>W 0 n)
  let LX := ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C X)
  let LY := ordinaryTaylorCoeffDot (intrinsicCurveRadialBodyDot C Y)
  let AX := fun n=>(ordinaryTaylorCoeffDot (intrinsicCurveInverseAdjointDot C X) n).toLinearMap
  let AY := fun n=>(ordinaryTaylorCoeffDot (intrinsicCurveInverseAdjointDot C Y) n).toLinearMap
  let DX := intrinsicCurve_radialAdjointData_dot C X hX
  let DY := intrinsicCurve_radialAdjointData_dot C Y hY
  have hXformal : FormalRadialAdjointDot B LX AX := intrinsicCurve_formalRadialAdjoint_dot C X hX
  have hYformal : FormalRadialAdjointDot B LY AY := intrinsicCurve_formalRadialAdjoint_dot C Y hY
  have hCoeff (i j : ℕ) : W i j=symmetricRadialBodyCoeffDot LX LY AX AY i j := by
    calc
      _=_ := intrinsicActualSymmetricRadialBody_coeff_formula_dot C X Y hX hY i j
      _=_ := actualSymmetricRadialBody_coeff_dot
        (intrinsicCurveRadialBodyDot C X) (intrinsicCurveRadialBodyDot C Y)
        (intrinsicCurveInverseAdjointDot C X) (intrinsicCurveInverseAdjointDot C Y)
        DX.radialAnalytic.contDiffAt DY.radialAnalytic.contDiffAt
        DX.inverseAdjointAnalytic.contDiffAt DY.inverseAdjointAnalytic.contDiffAt i j
  have hPure (n : ℕ) (hn : 0<n) : symmetricRadialBodyCoeffDot LX LY AX AY 0 n∈Grade (0,n) := by
    rw [←hCoeff]
    exact pureBracketGrade_second_dot B (fun n=>W n 0) (fun n=>W 0 n) n hn
  exact adjoint_second_grade_dot B LX LY AX AY hXformal hYformal Grade hPure
    (pureBracketGrade_bracket_dot B (fun n=>W n 0) (fun n=>W 0 n))

/-- The explicit bilinear bracket passed to the already checked
grade construction is exactly the genuine local LieRing
bracket of the actual chart. -/
theorem intrinsicActualFormalBracket_lie_dot (u v : E) :
    letI : LieRing E := intrinsicChartLieRingDot C
    forgetContinuousBracketDot (oneParamActualChartBracketDot C) u v= ⁅u,v⁆ := rfl

#print axioms intrinsicActualCurveRadialIncrementBody_near_eq_dot
#print axioms intrinsicActualSymmetricRadialBody_formula_dot
#print axioms intrinsicActualSymmetricRadialBody_formula_near_dot
#print axioms intrinsicActualSymmetricRadialBody_analytic_dot
#print axioms intrinsicActualSymmetricRadialBody_coeff_formula_dot
#print axioms intrinsicActualSymmetricRadialBody_first_axis_dot
#print axioms intrinsicActualSymmetricRadialBody_second_axis_dot
#print axioms intrinsicActualSymmetricRadialBody_pure_coeffs_dot
#print axioms intrinsicCurve_formalRadialAdjoint_dot
#print axioms intrinsicActualSymmetricRadialBody_pure_bracket_grade_dot
#print axioms intrinsicActualSymmetricRadialBody_half_second_grade_dot
#print axioms intrinsicActualFormalBracket_lie_dot

end Wigner.Supplement51.Parametric
