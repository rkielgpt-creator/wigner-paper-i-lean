module
public import OpposingCompRawBand
public import OpposingShellPlancherel
public import OpposingLowEnergyOperator

@[expose] public section

/-! The Fourier transform of the Riesz vector of a scalar row.
The conjugate reverses the Fourier sign, leaving a positive wave. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set FourierTransform Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {a b C u : ℝ} {G : ℝ → ℝ → ℂ}

def rowFourier (G : ℝ → ℝ → ℂ) (u ξ : ℝ) :=
  ∫ v, G u v * wave (2*π*ξ*v)

theorem row_plancherel (hc : Continuous (G u)) (hs : HasCompactSupport (G u)) :
    ∃ x : Data ℝ, (∀ f : Data ℝ, energyAction G f u = ⟪x,f⟫_ℂ) ∧
      ∀ᵐ ξ ∂volume, conj (pl ℝ x ξ) = rowFourier G u ξ := by
  let R := fun v => conj (G u v)
  have hR : Continuous R := Complex.conjCLE.continuous.comp hc
  have hk : HasCompactSupport R := hs.comp_left (by simp : conj (0:ℂ) = 0)
  have hm : MemLp R 2 := hR.memLp_of_hasCompactSupport hk
  let x := hm.toLp R
  have hx : ∀ᵐ v, x v = R v := hm.coeFn_toLp
  have hi : Integrable (fun v => x v) := (hR.integrable_of_hasCompactSupport hk).congr (Filter.EventuallyEq.symm hx)
  refine ⟨x,?_,?_⟩
  · intro f
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx] with v hv
    simp only [hv,RCLike.inner_apply',R,starRingEnd_apply,star_star]
  · filter_upwards [pl_ae x hi] with ξ hξ
    rw [hξ,Real.fourier_eq',← integral_conj,rowFourier]
    apply integral_congr_ae
    filter_upwards [hx] with v hv
    simp only [hv,R,wave,Real.inner_apply,smul_eq_mul,map_mul,← Complex.exp_conj,
      Complex.conj_ofReal,Complex.conj_I,starRingEnd_self_apply]
    rw [show -2*π*(v*ξ) = -(2*π*ξ*v) by ring,Complex.ofReal_neg,neg_mul_neg,mul_comm]

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
