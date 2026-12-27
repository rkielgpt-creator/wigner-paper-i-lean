module
public import OpposingAllRhoMask

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Comparable

variable {ι : Type} {a b c d v ε L : ℝ} {H : ι → VAmplitude} {f : ι → Params}

theorem rescale_mask (ha : 0 < a) (hv : 0 < v)
    (hf : ∀ i, (f i).rho ∈ Icc v 1) (hh : UniformChartMaskDot a b c d H) :
    UniformChartMaskDot (v^2*a) b c d (fun i => rescaleInput (f i) (H i)) := by
  have he : Control univ H := by
    apply zero_extension_control hh.control
    intro i x _ hn
    filter_upwards [(mask_compact a b c d).isClosed.isOpen_compl.mem_nhds hn] with y hy
    by_cases hp : y.1 ∈ basicBox a b c d
    · exact hh.band i y.1 y.2 (fun hg => hy ⟨hp,hg⟩)
    exact (hh.chartMask i).outside hp y.2
  refine ⟨fun i => (hh.smooth i).comp (by unfold rescaleCoord; fun_prop),
    rescale_support ha hv hf hh,fun i p g hg => hh.band i _ _ hg,?_⟩
  have hs : Control (maskBox (v^2*a) b c d) (fun i => rescaleCoord (f i).rho) := by
    refine sections (f:=fun x : ℝ × VPoint => rescaleCoord x.1 x.2) (mask_compact _ _ _ _)
      isCompact_Icc ?_ hf
    intro x hx
    have h : 0 < x.1 := hv.trans_le hx.1.1
    unfold rescaleCoord
    fun_prop (disch := positivity)
  exact he.comp hs (fun _ _ _ => mem_univ _)

theorem unit_shell {s : Params} (h : Shell ε L s) : Shell ε L (unitParams s) :=
  ⟨h.big,h.R,h.q,h.upper,h.eta,h.small,h.inner,h.g,one_pos,le_rfl⟩

theorem unit_band (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (n : ℕ) (s : Params) :
    radialBand e j χ (rescaleInput s H) n (unitParams s) = radialBand e j χ H n s := by
  funext u v
  have hx : v/inputScale (unitParams s)/s.rho^2 = v/inputScale s := by
    simp [inputScale,unitParams,div_eq_mul_inv,mul_assoc,mul_comm]
  unfold radialBand
  simp only [rescaleInput,Function.comp_apply,rescaleCoord,hx]
  rfl

#print axioms rescale_mask
#print axioms unit_shell
#print axioms unit_band

end Comparable
end Flandrin.OpposingTemporal.Stationary.Low
