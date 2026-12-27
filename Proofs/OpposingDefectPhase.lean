module
public import OpposingDefectCoords

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Defect

variable {s : Params} {β δ μ U W z g : ℝ}

theorem phase_deriv (hb : Band β δ μ) (hv : Valid δ s) (hz : z ∈ times) (U W : ℝ) :
    HasDerivAt (fun t => s.lambda * s.phase β t W U)
      (s.lambda * scale s.rho U * slope β (location s U W,z)) z := by
  have hh := alpha_deriv hb hv hz U W
  have hx := hb.domain (show (s.freq,z) ∈ disk δ ×ˢ times from ⟨hv.member,hz⟩)
  have hc : HasDerivAt (s.gammaZ β) (bandDz (lowC β) (s.freq,z)) z :=
    bandDz_actual (zero_lt_one.trans_le hb.base) .lowSecond hx
  have h := ((((hasDerivAt_id' z).sub (hh.mul_const U)).sub
    ((hc.mul_const (s.rho^2)).mul_const W)).add_const
      (s.detune*s.rho*√(U*W)*cos s.theta)).const_mul s.lambda
  convert h using 1 <;> try rfl
  have hq := scale_pos hv.radial U
  rw [slope,location_coord hv.radial]
  dsimp only [location]
  field_simp
  ring

theorem angular_deriv (hb : Band β δ μ) (hv : Valid δ (withG s g))
    (hz : z ∈ Icc (1/2:ℝ) 2) (hu : 0 ≤ U) (hw : 0 ≤ W) :
    HasDerivAt (fun t => lowNonresPhaseDot β s t U W g)
      (s.lambda * scale s.rho U * slope β (location (withG s g) U W,z)) z := by
  have hn : times ∈ 𝓝 z := Icc_mem_nhds (by linarith only [hz.1] : 1/4 < z)
    (by linarith only [hz.2] : z < 3)
  apply (phase_deriv hb hv (mem_of_mem_nhds hn) U W).congr_of_eventuallyEq
  filter_upwards [hn] with t ht
  exact lowNonres_author_phase_eq_dot hb hv ht hu hw

#print axioms phase_deriv
#print axioms angular_deriv

end Defect
end Flandrin.OpposingTemporal.Stationary.Low
