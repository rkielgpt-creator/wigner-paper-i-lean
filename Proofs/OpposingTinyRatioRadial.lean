module
public import OpposingTinyRatioBound

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
open Flandrin.OpposingByParts
namespace TinyRatio
attribute [local instance] Measure.Subtype.measureSpace


variable {a b c d r K : ℝ}

/-- One signed detuning integration and the strong temporal estimate.
The constant is uniform over arbitrary varying masks with mixed jet control,
and over the harmonic order. -/
theorem radial_detuning (hp : Panel a b c d r) (e : ℝ) (hK : 0 ≤ K) :
    ∃ ε t, 0 < ε ∧ 0 < t ∧
    ∀ (ι : Type) (f : ι → Params) (H : ι → VAmplitude) (j : ℕ) (L : ℝ) (χ : ℝ → ℂ),
      (∀ i, Shell ε L (f i)) → UniformChartMaskDot a b c d H → ContDiff ℝ ∞ χ →
      (∀ i, (f i).rho ≤ t*(f i).q ∧ (f i).eta ≤ K*(f i).rho) →
      ∃ C, 0 ≤ C ∧ ∀ i n, WholeBound (radialBand e j χ (H i) n (f i))
        (C*((f i).rho/(f i).q)/(f i).kappa) := by
  obtain ⟨δ,μ,A,h⟩ := chart_exists hp (shear_pos e)
  obtain ⟨ε,t,hε,ht,hd,hd8,hf⟩ := fixed_angle h hK
  refine ⟨ε,t,hε,ht,?_⟩
  intro I f H j L χ hs hh hχ hg
  let J := I × ↥(Icc (0:ℝ) (2*π))
  have hH : UniformChartMaskDot a b c d (fun i : J => H i.1) := by
    obtain ⟨S,hS,hsub,hzero⟩ := hh.space
    exact ⟨fun i => hh.smooth i.1,⟨S,hS,hsub,fun i => hzero i.1⟩,
      fun i => hh.band i.1,hh.control.pre Prod.fst⟩
  obtain ⟨C,hC,hB⟩ := hf J (fun i => withAngle (f i.1) i.2)
    (fun i => H i.1) j L χ (fun i => (hs i.1).angle _) hH hχ (fun i => hg i.1)
    (fun i => (abs_of_nonneg i.2.property.1).trans_le i.2.property.2)
  refine ⟨‖sphericalConstant‖*C,by positivity,?_⟩
  intro i n
  let D := C*((f i).rho/(f i).q)/(f i).kappa
  have hD : 0 ≤ D :=
    div_nonneg (mul_nonneg hC (div_nonneg (hs i).rho.le (hs i).q.le)) (hs i).kappa_pos.le
  have hχ' := hh.chartMask i
  have hj := nonres_harmonic_joint_dot hp h.band hd hd8 (hs i) j n hχ hχ'
  have hu := nonres_interval_bound_dot (by positivity : (0:ℝ) < 2*π) hj isCompact_Icc
    (hχ'.zero_family e j n χ (f i)) hD (fun θ hθ => hB (i,⟨θ,hθ⟩) n)
  have hm := hu.const (((2*π:ℝ):ℂ)⁻¹)
  rw [norm_inv,Complex.norm_of_nonneg (by positivity : 0 ≤ 2*π),sub_zero,
    inv_mul_cancel_left₀ (by positivity : 2*π ≠ 0)] at hm
  convert (radial_lift_low hp h.band hd hd8 j n hχ hχ' (hs i) hD hm) using 1
  unfold D
  ring

#print axioms radial_detuning

end TinyRatio
end Flandrin.OpposingTemporal.Stationary.Low
