module
public import WignerSupplementActualSignedRightFieldGeometricDot
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-! Actual uniform analytic radius from geometric ordinary
Taylor coefficients. In one real variable the continuous
multilinear series is uniquely determined by its diagonal
coefficients. The genuine coefficient series therefore
represents the actual function on a whole common interval
by the actual real analytic identity theorem, not merely
on parameter-dependent germs. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Set Metric
open scoped Topology ENNReal NNReal BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def paperScalarCoefficientFormalSeriesDot (a : ℕ→E) : FormalMultilinearSeries ℝ ℝ E :=
  fun n=>ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)

omit [CompleteSpace E] in
theorem paperScalarCoefficientFormalSeries_eval_dot (a : ℕ→E) (t : ℝ) (n : ℕ) :
    paperScalarCoefficientFormalSeriesDot a n (fun _=>t)=t^n • a n := by
  simp [paperScalarCoefficientFormalSeriesDot,ContinuousMultilinearMap.mkPiRing_apply]

omit [CompleteSpace E] in
theorem paperScalarCoefficientFormalSeries_radius_dot (a : ℕ→E) (C K : ℝ)
    (_hC : 0≤C) (hK : 1≤K) (h : ∀ n,‖a n‖≤C*K^n) :
    (ENNReal.ofReal K⁻¹)≤(paperScalarCoefficientFormalSeriesDot a).radius := by
  let r : ℝ≥0 := ⟨K⁻¹,by positivity⟩
  have hr : ENNReal.ofReal K⁻¹=(r:ℝ≥0∞) := by
    change ENNReal.ofReal ((r:ℝ))=_
    exact ENNReal.ofReal_coe_nnreal
  rw [hr]
  apply (paperScalarCoefficientFormalSeriesDot a).le_radius_of_bound C
  intro n
  rw [paperScalarCoefficientFormalSeriesDot,ContinuousMultilinearMap.norm_mkPiRing]
  change ‖a n‖*(K⁻¹)^n≤C
  calc
    _ ≤ C*K^n*(K⁻¹)^n := mul_le_mul_of_nonneg_right (h n) (by positivity)
    _ = C := by rw [mul_assoc,←mul_pow,mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans_le hK)),one_pow,mul_one]

omit [CompleteSpace E] in
theorem paperScalarCoefficientFormalSeries_mem_ball_dot (a : ℕ→E) (C K : ℝ)
    (hC : 0≤C) (hK : 1≤K) (h : ∀ n,‖a n‖≤C*K^n)
    (t : ℝ) (ht : |t|<K⁻¹) :
    t∈Metric.eball (0:ℝ) (paperScalarCoefficientFormalSeriesDot a).radius := by
  rw [Metric.mem_eball,edist_dist,Real.dist_eq,sub_zero]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mpr ht |>.trans_le
    (paperScalarCoefficientFormalSeries_radius_dot a C K hC hK h)

theorem paperScalarCoefficientFormalSeries_hasSum_dot (a : ℕ→E) (C K : ℝ)
    (hC : 0≤C) (hK : 1≤K) (h : ∀ n,‖a n‖≤C*K^n)
    (t : ℝ) (ht : |t|<K⁻¹) :
    HasSum (fun n=>t^n • a n) ((paperScalarCoefficientFormalSeriesDot a).sum t) := by
  have hh := (paperScalarCoefficientFormalSeriesDot a).hasSum
    (paperScalarCoefficientFormalSeries_mem_ball_dot a C K hC hK h t ht)
  simpa only [paperScalarCoefficientFormalSeries_eval_dot] using hh

theorem paperScalarCoefficientFormalSeries_analyticAt_dot (a : ℕ→E) (C K : ℝ)
    (hC : 0≤C) (hK : 1≤K) (h : ∀ n,‖a n‖≤C*K^n)
    (t : ℝ) (ht : |t|<K⁻¹) :
    AnalyticAt ℝ (paperScalarCoefficientFormalSeriesDot a).sum t := by
  have hpos : 0<(paperScalarCoefficientFormalSeriesDot a).radius :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (zero_lt_one.trans_le hK))).trans_le
      (paperScalarCoefficientFormalSeries_radius_dot a C K hC hK h)
  exact ((paperScalarCoefficientFormalSeriesDot a).hasFPowerSeriesOnBall hpos).analyticAt_of_mem
    (paperScalarCoefficientFormalSeries_mem_ball_dot a C K hC hK h t ht)

/-- Actual analytic germ equals its actual coefficient
formal series. This uses one-dimensional uniqueness of the
continuous multilinear map, not an assumed formal series. -/
theorem paperActualTaylorCoefficientFormalSeries_germ_dot (f : ℝ→E) (hf : AnalyticAt ℝ f 0) :
    f =ᶠ[𝓝 0] (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot f)).sum := by
  obtain ⟨p,r,h⟩ := hf
  have he : paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot f)=p := by
    funext n
    rw [paperScalarCoefficientFormalSeriesDot,ordinaryTaylorCoeff_eq_actual_series_diag_dot h n]
    exact (p n).mkPiRing_apply_one_eq_self
  rw [he]
  filter_upwards [Metric.eball_mem_nhds (0:ℝ) h.r_pos] with t ht
  simpa only [zero_add] using h.sum ht

/-- All literal actual curves in a geometric coefficient
family share a common smaller interval on which their actual
ordinary Taylor series converges to the actual functions.
The interval is chosen before the family parameter. -/
theorem paperUniformActualTaylorSeries_common_interval_dot {P : Type*}
    (f : P→ℝ→E) (T : ℝ) (hT : 0<T)
    (hf : ∀ p t,t∈Ioo (-T) T → AnalyticAt ℝ (f p) t)
    (hGeom : paperUniformTaylorGeomBoundDot f) :
    ∃ C K r : ℝ, 0≤C ∧ 1≤K ∧ 0<r ∧ 2*r≤T ∧ 2*r≤K⁻¹ ∧
      (∀ p n,‖ordinaryTaylorCoeffDot (f p) n‖≤C*K^n) ∧
      ∀ p t, |t|<2*r → HasSum (fun n=>t^n • ordinaryTaylorCoeffDot (f p) n) (f p t) := by
  obtain ⟨C,K,hC,hK,h⟩ := hGeom
  let r := min (T/2) (K⁻¹/2)
  have hr : 0<r := lt_min (by positivity) (by positivity)
  have hrT : 2*r≤T := by have hh := min_le_left (T/2) (K⁻¹/2); dsimp [r]; linarith
  have hrK : 2*r≤K⁻¹ := by have hh := min_le_right (T/2) (K⁻¹/2); dsimp [r]; linarith
  refine ⟨C,K,r,hC,hK,hr,hrT,hrK,h,?_⟩
  intro p t ht
  let a := ordinaryTaylorCoeffDot (f p)
  let g := (paperScalarCoefficientFormalSeriesDot a).sum
  let J := Ioo (-(2*r)) (2*r)
  have hJ₀ : (0:ℝ)∈J := ⟨by linarith,by linarith⟩
  have hfJ : AnalyticOnNhd ℝ (f p) J := by
    intro u hu
    exact hf p u ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hgJ : AnalyticOnNhd ℝ g J := by
    intro u hu
    exact paperScalarCoefficientFormalSeries_analyticAt_dot a C K hC hK (h p) u
      ((abs_lt.mpr hu).trans_le hrK)
  have he := paperActualTaylorCoefficientFormalSeries_germ_dot (f p)
    (hf p 0 ⟨by linarith, hT⟩)
  have hEq := hfJ.eqOn_of_preconnected_of_eventuallyEq hgJ
    ((convex_Ioo _ _).isPreconnected) hJ₀ he
  have hAt := hEq (abs_lt.mp ht)
  rw [hAt]
  exact paperScalarCoefficientFormalSeries_hasSum_dot a C K hC hK (h p) t (ht.trans_le hrK)

#print axioms paperScalarCoefficientFormalSeries_eval_dot
#print axioms paperScalarCoefficientFormalSeries_radius_dot
#print axioms paperScalarCoefficientFormalSeries_mem_ball_dot
#print axioms paperScalarCoefficientFormalSeries_hasSum_dot
#print axioms paperScalarCoefficientFormalSeries_analyticAt_dot
#print axioms paperActualTaylorCoefficientFormalSeries_germ_dot
#print axioms paperUniformActualTaylorSeries_common_interval_dot
end Wigner.SupplementPV.AnalyticWordControlDot
