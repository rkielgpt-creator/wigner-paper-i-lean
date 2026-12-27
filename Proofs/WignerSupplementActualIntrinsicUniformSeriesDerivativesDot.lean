module
public import WignerSupplementActualIntrinsicNormalizedAdjointDot
public import WignerSupplementActualUniformAnalyticSeriesDot

@[expose] public section

/-! A true analytic/geometric family gives actual uniform
all-order derivatives on one common smaller interval.
The one-variable series is the actual field on that interval,
by the existing analytic identity theorem; the actual
iterated-derivative series and summable polynomial-geometric
majorant yield the quantitative bound. Then specialize to the
literal intrinsic left/radial and both adjoint fields. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Filter Metric
open scoped Topology ContDiff BigOperators ENNReal NNReal

/-- Uniform actual one-variable derivative control from true
analyticity on a common interval and a geometric ordinary
coefficient bound. No separate radius per differentiation order
or per family member is used. -/
theorem intrinsicUniformActualGeom_derivative_dot {P E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : P→ℝ→E) (T : ℝ) (hT : 0<T)
    (hf : ∀ p t,t∈Ioo (-T) T → AnalyticAt ℝ (f p) t)
    (hGeom : paperUniformTaylorGeomBoundDot f) :
    ∃ C K r : ℝ,0≤C ∧ 1≤K ∧ 0<r ∧ 2*r≤T ∧ 2*r≤K⁻¹ ∧
      (∀ p n,‖ordinaryTaylorCoeffDot (f p) n‖≤C*K^n) ∧
      (∀ p t,|t|<2*r → HasSum (fun n=>t^n • ordinaryTaylorCoeffDot (f p) n) (f p t)) ∧
      paperUniformDerivativeBoundDot f (Ioo (-r) r) := by
  obtain ⟨C,K,r,hC,hK,hr,hrT,hrK,hcoef,hsum⟩ :=
    paperUniformActualTaylorSeries_common_interval_dot f T hT hf hGeom
  let a (p : P) := ordinaryTaylorCoeffDot (f p)
  let ps (p : P) := paperScalarCoefficientFormalSeriesDot (a p)
  have hPS (p : P) : HasFPowerSeriesOnBall (f p) (ps p) 0 (ENNReal.ofReal (2*r)) := by
    refine ⟨(ENNReal.ofReal_le_ofReal hrK).trans
        (paperScalarCoefficientFormalSeries_radius_dot (a p) C K hC hK (hcoef p)),
      ENNReal.ofReal_pos.mpr (by positivity),?_⟩
    intro t ht
    rw [Metric.mem_eball,edist_dist,Real.dist_eq,sub_zero] at ht
    have ht' : |t|<2*r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mp ht
    simpa only [zero_add,ps,paperScalarCoefficientFormalSeries_eval_dot,a] using hsum p t ht'
  refine ⟨C,K,r,hC,hK,hr,hrT,hrK,hcoef,hsum,?_⟩
  intro m
  let D : ℝ := C*K^m*((m:ℝ)+1)^m
  let M : ℕ→ℝ := fun n=>D*analyticScaledTailMajorDot 0 m K n
  have hD : 0≤D := by dsimp [D]; positivity
  have hM (n : ℕ) : 0≤M n := mul_nonneg hD
    (analyticScaledTailMajor_nonneg_dot 0 m K (zero_lt_one.trans_le hK) n)
  have hsM : Summable M := (analyticScaledTailMajor_summable_dot 0 m K hK).mul_left D
  refine ⟨∑' n,M n,tsum_nonneg hM,?_⟩
  intro p t ht
  have htAbs : |t|<r := abs_lt.mpr ht
  have htLarge : |t|<2*r := htAbs.trans (by linarith)
  have htBall : t∈Metric.eball (0:ℝ) (ENNReal.ofReal (2*r)) := by
    rw [Metric.mem_eball,edist_dist,Real.dist_eq,sub_zero]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mpr htLarge
  have hk₀ : 0<K := zero_lt_one.trans_le hK
  have hhalf : (K⁻¹:ℝ)/2=1/(2*K) := by field_simp [ne_of_gt hk₀]
  have htSmall : |t|≤1/(2*K) := by rw [←hhalf]; linarith
  let z (n : ℕ) := (t^n*(((n+m).factorial:ℝ)/(n.factorial:ℝ))) • a p (n+m)
  have hz : HasSum z (iteratedDeriv m (f p) t) :=
    iteratedDeriv_ordinaryTaylorCoeff_hasSum_onBall_dot (f p) (ps p) _ (hPS p) t htBall m
  have hTerm (n : ℕ) : ‖z n‖≤M n := by
    have hFac : 0≤((n+m).factorial:ℝ)/(n.factorial:ℝ) := by positivity
    have hPow : |t|^n≤(1/(2*K))^n := pow_le_pow_left₀ (abs_nonneg _) htSmall n
    have hFacB := ordinaryTaylor_risingFactorial_le_dot n m
    calc
      _ = |t|^n*(((n+m).factorial:ℝ)/(n.factorial:ℝ))*‖a p (n+m)‖ := by
        simp only [z,norm_smul,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hFac]
      _ ≤ ((1/(2*K))^n*(((n:ℝ)+1)*((m:ℝ)+1))^m)*(C*K^(n+m)) :=
        mul_le_mul (mul_le_mul hPow hFacB hFac (by positivity)) (hcoef p (n+m))
          (norm_nonneg _) (by positivity)
      _ = M n := by
        simp only [M,D,analyticScaledTailMajorDot,Nat.sub_zero,mul_pow,pow_add]
        ring
  change ‖iteratedDeriv m (f p) t‖∈Iic (∑' n,M n)
  apply isClosed_Iic.mem_of_tendsto ((continuous_norm.tendsto _).comp hz)
  refine Eventually.of_forall fun S=>?_
  change ‖∑ n∈S,z n‖≤∑' n,M n
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _=>hTerm n)).trans
    (hsM.sum_le_tsum S (fun n _=>hM n)))

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- True common local analytic interval for all literal scaled
versions of one actual original curve. Actual left increments
are analytic at the physical basepoint, which supplies the
literal scaled derivative on a neighborhood of each point.
The interval is chosen BEFORE the real scale |s|≤1. -/
theorem intrinsicActualScaledCurve_analytic_common_dot (Z : ℝ→G)
    (hZ : PaperAnalyticGroupCurveDot C Z) :
    ∃ r : ℝ,0<r ∧ ∀ s : ℝ,|s|≤1 → ∀ t : ℝ,t∈Ioo (-r) r →
      AnalyticAt ℝ (intrinsicCurveLeftBodyDot C (fun u=>Z (s*u))) t ∧
      AnalyticAt ℝ (intrinsicCurveRadialBodyDot C (fun u=>Z (s*u))) t ∧
      AnalyticAt ℝ (intrinsicCurveInverseAdjointDot C (fun u=>Z (s*u))) t ∧
      AnalyticAt ℝ (intrinsicCurveForwardAdjointDot C (fun u=>Z (s*u))) t := by
  have hA := intrinsicCurve_adjoint_analytic_dot C Z hZ
  have hNear := (intrinsicCurve_increment_analytic_near_dot C Z hZ).and
    ((intrinsicCurve_leftBody_analytic_dot C Z hZ).eventually_analyticAt.and
      (hA.2.eventually_analyticAt.and hA.1.eventually_analyticAt))
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨r,hr,?_⟩
  intro s hs t ht
  have hst : s*t∈Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul]
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg t)).trans_lt
      (by simpa only [one_mul] using abs_lt.mpr ht)
  have hAt := hR hst
  have hScale : AnalyticAt ℝ (fun u : ℝ=>s*u) t := analyticAt_const.mul analyticAt_id
  have hL : AnalyticAt ℝ (fun u=>s • intrinsicCurveLeftBodyDot C Z (s*u)) t :=
    analyticAt_const.smul (hAt.2.1.comp hScale)
  have he : (fun u=>s • intrinsicCurveLeftBodyDot C Z (s*u)) =ᶠ[𝓝 t]
      intrinsicCurveLeftBodyDot C (fun u=>Z (s*u)) := by
    have hc : ContinuousAt (fun u : ℝ=>s*u) t :=
      (continuous_const.mul continuous_id).continuousAt
    filter_upwards [hc.eventually (Metric.isOpen_ball.mem_nhds hst)] with u hu
    have hu' := (hR hu).1
    symm
    rw [intrinsicCurveLeftBody_actual_dot]
    exact (oneParamActualScaledLine_leftIncrement_hasDerivAt_dot C (fun _ : ℝ=>Z) 0 s u hu').deriv
  have hL' := hL.congr he
  exact ⟨hL',analyticAt_id.smul hL',hAt.2.2.1.comp hScale,hAt.2.2.2.comp hScale⟩

/-- Exact radial coefficient geometric control from the true
ordinary left field. At degree zero the radial field vanishes;
for degree n+1 its coefficient is exactly the left coefficient
at n. This preserves the same common geometry and scales. -/
theorem intrinsicActualRadialGeom_of_left_dot {P : Type*} {m : ℕ}
    (L : Type*) [AddCommGroup L] [Module ℝ L]
    (b : P→Module.Basis (Fin m) ℝ L) (q : E→ₗ[ℝ]L) (Z : P→ℝ→G)
    (hZ : ∀ p,PaperAnalyticGroupCurveDot C (Z p))
    (hGeom : paperUniformTaylorGeomBoundDot (fun p=>intrinsicActualBasisLeftBodyDot C (b p) q (Z p))) :
    paperUniformTaylorGeomBoundDot (fun p=>intrinsicActualBasisRadialBodyDot C (b p) q (Z p)) := by
  obtain ⟨A,K,hA,hK,h⟩ := hGeom
  refine ⟨A,K,hA,hK,?_⟩
  intro p n
  have hEq : intrinsicActualBasisRadialBodyDot C (b p) q (Z p)=
      (fun t=>t • intrinsicActualBasisLeftBodyDot C (b p) q (Z p) t) := by
    funext t
    simp only [intrinsicActualBasisRadialBodyDot,intrinsicActualBasisLeftBodyDot,
      intrinsicCurveRadialBodyDot,map_smul]
  have hL : AnalyticAt ℝ (intrinsicActualBasisLeftBodyDot C (b p) q (Z p)) 0 :=
    ((intrinsicBasisAmbientCoordinateDot (b p) q).analyticAt
      (intrinsicCurveLeftBodyDot C (Z p) 0)).comp
      (intrinsicCurve_leftBody_analytic_dot C (Z p) (hZ p))
  dsimp only
  rw [hEq]
  cases n with
  | zero =>
    simp only [ordinaryTaylorCoeff_zero_dot,zero_smul,norm_zero,pow_zero,mul_one]
    exact hA
  | succ k =>
    rw [ordinaryTaylorCoeff_t_smul_succ_dot _ k hL.contDiffAt,pow_succ]
    exact (h p k).trans (by
      rw [←mul_assoc]
      exact le_mul_of_one_le_right (by positivity) hK)

#print axioms intrinsicUniformActualGeom_derivative_dot
#print axioms intrinsicActualScaledCurve_analytic_common_dot
#print axioms intrinsicActualRadialGeom_of_left_dot
end Wigner.Supplement51.Parametric
