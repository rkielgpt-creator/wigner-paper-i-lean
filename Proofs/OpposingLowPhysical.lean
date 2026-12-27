module
public import OpposingLowAmplitude

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {s : Params} {z U W : ℝ}

theorem Valid.undamped (h : Valid δ s) (hb : Band β δ μ)
    (hz : z ∈ times) (hu : 0 ≤ U) (hw : 0 ≤ W) :
    Wigner.Opposing.Tube.exponent β (frequency 0 (s.q*z)) (s.time β z) (s.X U) (s.Y W) =
      ((s.lambda * (s.phase β z W U - z) : ℝ) : ℂ)*Complex.I := by
  have hR := zero_lt_one.trans_le h.radius
  have hq := h.qpos
  have hx : squareNorm (s.X U) = s.R*U := by
    unfold Params.X
    rw [squareNorm_scale,Real.sq_sqrt hR.le,squareX hu]
  have hy : squareNorm (s.Y W) = s.q^2*s.R*(s.rho^2*W) := by
    unfold Params.Y Params.direction
    rw [squareNorm_scale,mul_pow,Real.sq_sqrt hR.le,squareY hw]
  have hd : scalarProd (s.X U) (s.Y W) = s.q*s.R*(s.rho*√(U*W)*Real.cos s.theta) := by
    unfold Params.X Params.Y Params.direction
    rw [scalarProd_scale,mixed hu,show √s.R*(s.q*√s.R)=s.q*(√s.R)^2 by ring,Real.sq_sqrt hR.le]
  obtain ⟨ha,hc,hg⟩ := undamped_coefficients (zero_lt_one.trans_le hb.base).ne'
    (mul_pos hq (times_pos hz)).ne' (s.time β z)
  obtain ⟨hu',hv'⟩ := h.time_coefficients hb hz
  have he := ((eq_div_iff hq.ne').mp hu').symm
  unfold Wigner.Opposing.Tube.exponent
  rw [ha,hc,hg,hx,hy,hd,he,h.detuning hb hz]
  unfold Params.phase Params.lambda
  rw [hv']
  push_cast
  ring

theorem Valid.exponential (h : Valid δ s) (hb : Band β δ μ)
    (hz : z ∈ times) (hu : 0 ≤ U) (hw : 0 ≤ W) :
    Complex.exp (((s.lambda*z : ℝ) : ℂ)*Complex.I +
      Wigner.Opposing.Tube.exponent β (frequency (1/s.R) (s.q*z)) (s.time β z) (s.X U) (s.Y W)) =
    s.gaussian β z W U * wave (s.lambda*s.phase β z W U) := by
  rw [Params.gaussian,wave,← Complex.exp_add,h.exact_residual hb hz,h.undamped hb hz hu hw]
  congr 1
  push_cast
  ring

/-- Exact energy kernel before moving the damping into the amplitude.
The scalar weight and angular cutoffs are part of H. -/
def kernel (β : ℝ) (s : Params) (H : Amp) (U W : ℝ) :=
  (↑(s.lambda*s.rho):ℂ) * ∫ z in (1/2:ℝ)..2, H z W U *
    Complex.exp (((s.lambda*z : ℝ) : ℂ)*Complex.I +
      Wigner.Opposing.Tube.exponent β (frequency (1/s.R) (s.q*z)) (s.time β z) (s.X U) (s.Y W))

theorem Chart.kernel_eq {H : Amp} (h : Chart β a b c d r δ μ A) (hv : Valid δ s)
    (hs : Stationary.interior a b c d (1/2) 2 (entry H)) :
    kernel β s H = original (1/2) 2 s.lambda s.rho
      (temporalPhase (s.alphaZ β) (s.gammaZ β) s.field s.rho) (s.attach β H) := by
  funext U W
  rw [← s.phase_eq]
  unfold original kernel
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hz
  by_cases hh : H z W U = 0
  · simp only [Params.attach,hh,zero_mul]
  · have hm := hs.subset (subset_tsupport _ (show
        (W,z,U) ∈ Function.support (Function.uncurry (entry H)) from hh))
    have hu : 0 ≤ U := (h.panel.margin.trans h.panel.right).le.trans hm.2.2.1
    have hw : 0 ≤ W := (h.panel.margin.trans h.panel.left).le.trans hm.1.1.le
    have ht := h.panel.inside (collar.inside h.panel.margin hz)
    simp only [hv.exponential h.band ht hu hw,Params.attach,mul_assoc]

end Flandrin.OpposingTemporal.Stationary.Low
