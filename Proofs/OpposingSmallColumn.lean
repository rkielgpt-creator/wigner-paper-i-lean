module
public import OpposingSmallPacket
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! Norm estimate for a weak integral of shell-filtered columns. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Filter Real Set Metric
open scoped SchwartzMap ComplexInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {R D : ℝ}

def windowNorm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (R : ℝ) : ℝ :=
  let hs : MeasurableSet (closedBall (0:V) R) := measurableSet_closedBall
  let hm : volume (closedBall (0:V) R) ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  ‖indicatorConstLp 2 hs hm (1:ℝ)‖

theorem windowNorm_nonneg (R : ℝ) : 0 ≤ windowNorm V R := norm_nonneg _

theorem integral_norm_window (R : ℝ) (f : Space V) :
    (∫ y in closedBall 0 R, ‖f y‖) ≤ windowNorm V R * ‖f‖ := by
  have hs : MeasurableSet (closedBall (0:V) R) := measurableSet_closedBall
  have hm : volume (closedBall (0:V) R) ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  let g := (Lp.memLp f).norm.toLp (fun y => ‖f y‖)
  have he : (g : V → ℝ) =ᵐ[volume] (fun y => ‖f y‖) :=
    (Lp.memLp f).norm.coeFn_toLp
  have hg : ‖g‖ ≤ ‖f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he] with y hy
    rw [hy,norm_norm]
  have hi : (∫ y in closedBall 0 R, ‖f y‖) =
      inner ℝ (indicatorConstLp 2 hs hm (1:ℝ)) g := by
    rw [L2.inner_indicatorConstLp_one]
    exact integral_congr_ae (he.symm.filter_mono (ae_mono Measure.restrict_le_self))
  rw [hi]
  exact (real_inner_le_norm (indicatorConstLp 2 hs hm (1:ℝ)) g).trans
    (mul_le_mul_of_nonneg_left hg (norm_nonneg _))

theorem pair_column_bound (f g : Space V) (T : Space V →L[ℂ] Space V)
    (K : V → Space V) (hD : 0 ≤ D) (hK : ∀ y, ‖y‖ ≤ R → ‖T (K y)‖ ≤ D) :
    ‖∫ y in closedBall 0 R, f y * ⟪T.adjoint g,K y⟫‖ ≤
      (‖g‖ * D) * (windowNorm V R * ‖f‖) := by
  have hm : volume (closedBall (0:V) R) ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  have h : Integrable (fun y => ‖f y‖) (volume.restrict (closedBall 0 R)) :=
    (integrableOn_Lp_of_measure_ne_top f fact_one_le_two_ennreal.elim hm).norm
  refine (norm_integral_le_of_norm_le (h.const_mul (‖g‖ * D)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    rw [norm_mul,ContinuousLinearMap.adjoint_inner_left,mul_comm ‖f y‖]
    rw [mem_closedBall,dist_zero_right] at hy
    exact mul_le_mul_of_nonneg_right
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hK y hy) (norm_nonneg _)))
      (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_norm_window R f) (by positivity)

#print axioms integral_norm_window
#print axioms pair_column_bound
end Flandrin.OpposingCutoff.Small
