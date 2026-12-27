module
public import WignerSupplementActualUniformAnalyticSeriesDot
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-! Compact coefficient arrays and joint derivative continuity
of their actual scalar-parameter analytic sums. Coefficients
have product topology and individual compact finite-dimensional
balls. Uniform geometric bounds on every coefficient give
a summable derivative majorant for every finite order on a
single radius. No limit Lie group or ambient full rank. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Set Metric
open scoped Topology ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def paperGeometricCoefficientBoxDot (E : Type*) [NormedAddCommGroup E] (C K : ℝ) : Set (ℕ→E) :=
  {a | ∀ n,‖a n‖≤C*K^n}

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem paperGeometricCoefficientBox_isCompact_dot [ProperSpace E] (C K : ℝ) :
    IsCompact (paperGeometricCoefficientBoxDot E C K) := by
  have h := isCompact_pi_infinite (s:=fun n : ℕ=>closedBall (0:E) (C*K^n))
    (fun n=>isCompact_closedBall (0:E) (C*K^n))
  convert h using 1
  ext a
  simp only [paperGeometricCoefficientBoxDot,mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem paperGeometricCoefficientBox_closure_isCompact_dot [ProperSpace E] (C K : ℝ)
    (A : Set (ℕ→E)) (hA : A⊆paperGeometricCoefficientBoxDot E C K) :
    IsCompact (closure A) :=
  (paperGeometricCoefficientBox_isCompact_dot (E:=E) C K).of_isClosed_subset isClosed_closure
    (closure_minimal hA (paperGeometricCoefficientBox_isCompact_dot (E:=E) C K).isClosed)

def paperScalarCoefficientDerivativeTermDot (a : ℕ→E) (p n : ℕ) (t : ℝ) : E :=
  paperPowerMonomialDerivativeDot n p t • a n

def paperScalarCoefficientDerivativeSeriesDot (a : ℕ→E) (p : ℕ) (t : ℝ) : E :=
  ∑' n : ℕ,paperScalarCoefficientDerivativeTermDot a p n t

omit [CompleteSpace E] in
/-- Exact derivative-series majorant on the common half-radius.
The natural truncated exponent handles n<p without negative
exponents or any positive lower bound on |t|. -/
theorem paperScalarCoefficientDerivativeTerm_major_dot (a : ℕ→E) (C K : ℝ)
    (_hC : 0≤C) (hK : 1≤K) (ha : a∈paperGeometricCoefficientBoxDot E C K)
    (p n : ℕ) (t : ℝ) (ht : |t|≤1/(2*K)) :
    ‖paperScalarCoefficientDerivativeTermDot a p n t‖≤C*analyticScaledTailMajorDot p p K n := by
  have hD : (n.descFactorial p:ℝ)≤(n:ℝ)^p := by exact_mod_cast Nat.descFactorial_le_pow n p
  have hD' : (n.descFactorial p:ℝ)≤((n:ℝ)+1)^p :=
    hD.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have ht' : |t|^(n-p)≤(1/(2*K))^(n-p) := pow_le_pow_left₀ (abs_nonneg _) ht _
  have hA : ‖a n‖≤C*K^n := ha n
  unfold paperScalarCoefficientDerivativeTermDot paperPowerMonomialDerivativeDot analyticScaledTailMajorDot
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤(n.descFactorial p:ℝ)),abs_pow]
  calc
    _ ≤ (((n:ℝ)+1)^p*(1/(2*K))^(n-p))*(C*K^n) :=
      mul_le_mul (mul_le_mul hD' ht' (by positivity) (by positivity)) hA (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem paperScalarCoefficientDerivativeSeries_hasDerivAt_dot (a : ℕ→E) (C K : ℝ)
    (hC : 0≤C) (hK : 1≤K) (ha : a∈paperGeometricCoefficientBoxDot E C K)
    (p : ℕ) (t : ℝ) (ht : t∈Ioo (-(1/(2*K))) (1/(2*K))) :
    HasDerivAt (paperScalarCoefficientDerivativeSeriesDot a p)
      (paperScalarCoefficientDerivativeSeriesDot a (p+1) t) t := by
  have hM (j : ℕ) : Summable (fun n=>C*analyticScaledTailMajorDot j j K n) :=
    (analyticScaledTailMajor_summable_dot j j K hK).mul_left C
  have hU := tendstoUniformlyOn_tsum (hM p)
    (s:=Ioo (-(1/(2*K))) (1/(2*K)))
    (f:=fun n s=>paperScalarCoefficientDerivativeTermDot a p n s)
    (fun n s hs=>paperScalarCoefficientDerivativeTerm_major_dot a C K hC hK ha p n s (abs_lt.mpr hs).le)
  have hV := tendstoUniformlyOn_tsum (hM (p+1))
    (s:=Ioo (-(1/(2*K))) (1/(2*K)))
    (f:=fun n s=>paperScalarCoefficientDerivativeTermDot a (p+1) n s)
    (fun n s hs=>paperScalarCoefficientDerivativeTerm_major_dot a C K hC hK ha (p+1) n s (abs_lt.mpr hs).le)
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hV
    (Eventually.of_forall (fun S s _=>HasDerivAt.fun_sum (fun n _=>
      (paperPowerMonomial_hasDerivAt_dot n p s).smul_const (a n))))
    (fun s hs=>hU.tendsto_at hs) ht

/-- The actual iterated derivatives of each coefficient sum
are the literal termwise derivative series on one interval. -/
theorem paperScalarCoefficientSeries_iteratedDeriv_dot (a : ℕ→E) (C K : ℝ)
    (hC : 0≤C) (hK : 1≤K) (ha : a∈paperGeometricCoefficientBoxDot E C K)
    (p : ℕ) (t : ℝ) (ht : t∈Ioo (-(1/(2*K))) (1/(2*K))) :
    iteratedDeriv p (paperScalarCoefficientFormalSeriesDot a).sum t=
      paperScalarCoefficientDerivativeSeriesDot a p t := by
  induction p generalizing t with
  | zero =>
    simp only [iteratedDeriv_zero,paperScalarCoefficientDerivativeSeriesDot,
      paperScalarCoefficientDerivativeTermDot,paperPowerMonomialDerivativeDot,Nat.descFactorial_zero,
      Nat.cast_one,one_mul,Nat.sub_zero,FormalMultilinearSeries.sum,paperScalarCoefficientFormalSeries_eval_dot]
  | succ p ih =>
    have he : iteratedDeriv p (paperScalarCoefficientFormalSeriesDot a).sum =ᶠ[𝓝 t]
        paperScalarCoefficientDerivativeSeriesDot a p :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs=>ih s hs
    rw [iteratedDeriv_succ,he.deriv_eq]
    exact (paperScalarCoefficientDerivativeSeries_hasDerivAt_dot a C K hC hK ha p t ht).deriv

/-- Joint continuity in the whole product-topology
coefficient array and scalar parameter, for every actual
derivative order, on the compact box and common radius. -/
theorem paperScalarCoefficientDerivativeSeries_joint_continuousOn_dot (C K : ℝ)
    (hC : 0≤C) (hK : 1≤K) (p : ℕ) :
    ContinuousOn (fun z : (ℕ→E)×ℝ=>paperScalarCoefficientDerivativeSeriesDot z.1 p z.2)
      (paperGeometricCoefficientBoxDot E C K ×ˢ Icc (-(1/(2*K))) (1/(2*K))) := by
  apply continuousOn_tsum
    (u:=fun n=>C*analyticScaledTailMajorDot p p K n)
    (f:=fun n (z : (ℕ→E)×ℝ)=>paperScalarCoefficientDerivativeTermDot z.1 p n z.2)
  · intro n
    have hEval : Continuous (fun z : (ℕ→E)×ℝ=>z.1 n) :=
      (continuous_apply n).comp continuous_fst
    have hScalar : Continuous (fun z : (ℕ→E)×ℝ=>paperPowerMonomialDerivativeDot n p z.2) :=
      continuous_const.mul (continuous_snd.pow _)
    exact (hScalar.smul hEval).continuousOn
  · exact (analyticScaledTailMajor_summable_dot p p K hK).mul_left C
  · intro n z hz
    exact paperScalarCoefficientDerivativeTerm_major_dot z.1 C K hC hK hz.1 p n z.2 (abs_le.mpr hz.2)

theorem paperScalarCoefficientSeries_iteratedDeriv_joint_continuousOn_dot (C K : ℝ)
    (hC : 0≤C) (hK : 1≤K) (p : ℕ) :
    ContinuousOn (fun z : (ℕ→E)×ℝ=>iteratedDeriv p (paperScalarCoefficientFormalSeriesDot z.1).sum z.2)
      (paperGeometricCoefficientBoxDot E C K ×ˢ Ioo (-(1/(2*K))) (1/(2*K))) := by
  have h := paperScalarCoefficientDerivativeSeries_joint_continuousOn_dot (E:=E) C K hC hK p
  apply (h.mono (Set.prod_mono_right Ioo_subset_Icc_self)).congr
  intro z hz
  exact paperScalarCoefficientSeries_iteratedDeriv_dot z.1 C K hC hK hz.1 p z.2 hz.2

#print axioms paperGeometricCoefficientBox_isCompact_dot
#print axioms paperGeometricCoefficientBox_closure_isCompact_dot
#print axioms paperScalarCoefficientDerivativeTerm_major_dot
#print axioms paperScalarCoefficientDerivativeSeries_hasDerivAt_dot
#print axioms paperScalarCoefficientSeries_iteratedDeriv_dot
#print axioms paperScalarCoefficientDerivativeSeries_joint_continuousOn_dot
#print axioms paperScalarCoefficientSeries_iteratedDeriv_joint_continuousOn_dot
end Wigner.SupplementPV.AnalyticWordControlDot
