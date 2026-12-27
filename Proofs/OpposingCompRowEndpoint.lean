module
public import OpposingCompRowCost

@[expose] public section

/-! The exact operator bound for the Fourier bands outside the
selected input slope window, after the output defect cutoff. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set FourierTransform Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {s : Params} {e a b c₂ d₂ C : ℝ} {j n : ℕ} {χ : ℝ → ℂ} {H : VAmplitude}
variable {i r k : ℤ}

theorem OffBandFourier.opNorm {A : Operator ℝ} {x y : ℝ}
    (h : OffBandFourier e j χ H n s a b i k C) (hC : 0 ≤ C)
    (hR : 0 < s.R) (hq : s.q = dyadic i) (hρ : s.rho = dyadic r)
    (hM : 1 ≤ s.M) (hd : c₂ ≤ d₂)
    (hA : Represents (radialBand e j χ H n s) A)
    (hc : Continuous (Function.uncurry (radialBand e j χ H n s)))
    (hs : ∀ u v, v ∉ Icc x y → radialBand e j χ H n s u v = 0) :
    ‖(posOp (defect s.R c₂ d₂ r)).comp (A.comp (freqOp (offBand a b i k)))‖ ≤
      2*√(d₂-c₂)*C*(√(1/2:ℝ))^k.natAbs / s.M := by
  have hρ' : 0 < s.rho := hρ.symm ▸ dyadic_pos _
  refine le_trans ?_ (offBand_cost hR hq hρ hM hC hd k)
  exact offBand_norm hR hd (by positivity) hA hc hs (h.row_bound hC hR hq hρ')

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
