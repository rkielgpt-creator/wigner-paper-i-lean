module
public import WignerSteinStreetActualFullWordAmplitudeDot

@[expose] public section
noncomputable section
namespace WignerPaperISteinStreet
open Matrix NormedSpace Complex MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator BigOperators ENNReal

theorem ScalarCancellationProfileDot.tsupport_subset {r A:ℝ} {ψ:ℝ→ℂ}
    (h:ScalarCancellationProfileDot r A ψ) :
    tsupport ψ⊆Metric.closedBall 0 r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro t ht
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
  exact le_of_not_ge (fun he=>ht (h.vanish t he))

theorem ScalarCancellationProfileDot.compact {r A:ℝ} {ψ:ℝ→ℂ}
    (h:ScalarCancellationProfileDot r A ψ) : HasCompactSupport ψ :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h.tsupport_subset

theorem ScalarCancellationProfileDot.integrable {r A:ℝ} {ψ:ℝ→ℂ}
    (h:ScalarCancellationProfileDot r A ψ) : Integrable ψ volume :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

theorem ScalarCancellationProfileDot.mass_bound {r A:ℝ} {ψ:ℝ→ℂ}
    (hr:0<r) (hA:0≤A) (h:ScalarCancellationProfileDot r A ψ) :
    (∫ t,‖ψ t‖)≤2*r*A := by
  have hh:=compact_amplitude_mass_dot (isCompact_closedBall (0:ℝ) r)
    measurableSet_closedBall h.smooth.continuous h.tsupport_subset hA
    (fun t _=>h.norm_bound t)
  rw [Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity)] at hh
  linarith

#print axioms ScalarCancellationProfileDot.mass_bound
end WignerPaperISteinStreet
