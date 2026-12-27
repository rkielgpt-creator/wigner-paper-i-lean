module
public import OpposingCompFactors

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {e a b c d r δ μ ε L : ℝ} {s : Params}

theorem argument_eq (hb : Band (shearB e) δ μ) (hd : 2*ε ≤ δ)
    (hs : Shell ε L s) {p : Physical} (hx : p.2.1 ∈ Icc (1/2:ℝ) 2) {g : ℝ} (hg : g ∈ gBand) :
    argument (shearB e) (frequency (1/s.R) (s.q*p.2.1))
      ((withG s g).time (shearB e) p.2.1) (outEnergy s p.2.2) (inEnergy s p.1) =
      -(s.kappa:ℂ) * (anti s.args (p,g))⁻¹ := by
  let z := p.2.1
  let t := (withG s g).time (shearB e) z
  let ξ := frequency (1/s.R) (s.q*z)
  have hz : z ∈ times := ⟨by unfold z; linarith [hx.1],by unfold z; linarith [hx.2]⟩
  have hv := ((hs.within hg).valid (by linarith [hb.small])).mono hd
  have ht := hv.detuning hb hz
  have hq := reciprocal_exact (σ:=1/s.R) (η:=s.eta) (g:=g)
    (zero_lt_one.trans_le hb.base) hs.q (times_pos hz) hs.eta rfl ht
  change (s.eta:ℂ) / coeffC (shearB e) ξ t = reciprocal (point s.args (p,g)) at hq
  have hR := zero_lt_one.trans_le hs.R
  have hQ := hs.q
  have hρ := hs.rho
  have hη := Complex.ofReal_ne_zero.mpr hs.eta.ne'
  have he : outEnergy s p.2.2*inEnergy s p.1 = (s.q*s.R*s.rho)^2*(p.2.2*p.1) := by
    unfold outEnergy inEnergy
    ring
  rw [argument,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),anti,← hq]
  change coeffC (shearB e) ξ t * _ = _
  simp only [Params.kappa,Params.lambda,Complex.ofReal_mul,div_eq_mul_inv,inv_neg,
    inv_inv,mul_inv_rev]
  field_simp

def trace (n : ℕ) (D w k : ℂ) (θ : ℝ) :=
  k*wave (-(n:ℝ)*θ)*Complex.exp (D+w*Real.cos θ)

theorem trace_deriv (n : ℕ) (D w k : ℂ) (θ : ℝ) :
    HasDerivAt (trace n D w k)
      (-w*(sin θ:ℂ)*trace n D w k θ - (n:ℂ)*Complex.I*trace n D w k θ) θ := by
  have h₁ := ((((hasDerivAt_id' θ).const_mul (-(n:ℝ))).ofReal_comp.mul_const Complex.I).cexp).const_mul k
  have h₂ := (((hasDerivAt_cos θ).ofReal_comp.const_mul w).const_add D).cexp
  convert h₁.mul h₂ using 1
  · rfl
  unfold trace wave
  push_cast
  ring

theorem trace_mode (n : ℕ) (D w k α : ℂ) (κ : ℝ) (ha : α ≠ 0)
    (hw : w = -(κ:ℂ)*α⁻¹) :
    Mode n κ (trace n D w k) (trace n D w (k*α)) (trace n D w (k*α⁻¹)) := by
  have hc (v : ℂ) : Continuous (trace n D w v) := by unfold trace wave; fun_prop
  refine ⟨hc _,hc _,hc _,?_,?_,?_⟩
  · have h : wave (-(n:ℝ)*(2*π)) = 1 := by
      unfold wave
      convert Complex.exp_int_mul_two_pi_mul_I (-(n:ℤ)) using 2
      push_cast
      ring
    unfold trace
    rw [h]
    simp [wave]
  · intro x
    convert trace_deriv n D w (k*α) x using 1
    unfold trace
    rw [hw]
    push_cast
    field_simp
  · intro x
    convert trace_deriv n D w k x using 1
    unfold trace
    rw [hw]
    push_cast
    ring

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

