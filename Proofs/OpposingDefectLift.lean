module
public import OpposingDefectHilbert

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Defect

def exterior (β a b : ℝ) (s : Params) :=
  {u : ℝ | 4*s.R-u ∉ Icc (s.R*s.rho^2*lower β a) (s.R*s.rho^2*upper β b)}

def lost (β a b : ℝ) (s : Params) (G : ℝ → ℝ → ℂ) :=
  (exterior β a b s).indicator G

variable {a b c d r e δ μ ε β C L : ℝ} {s : Params}

theorem exterior_iff (h : 0 < s.R) (U : ℝ) :
    s.R * U ∈ exterior β a b s ↔ away β a b s.rho U := by
  change 4*s.R-s.R*U ∉ _ ↔ _
  rw [show 4*s.R-s.R*U = s.R*(4-U) by ring,
    show s.R*s.rho^2*lower β a = s.R*(lower β a*s.rho^2) by ring,
    show s.R*s.rho^2*upper β b = s.R*(upper β b*s.rho^2) by ring]
  simp only [away,mem_Icc,mul_le_mul_iff_right₀ h]

theorem radial_whole (hp : Panel a b c d r) (hb : Band (shearB e) δ μ)
    (hd : 2*ε ≤ δ) (hε : ε ≤ 1/(8*shearB e))
    (j n : ℕ) {χ : ℝ → ℂ} {H : VAmplitude} (hχ : ContDiff ℝ ∞ χ)
    (hh : ChartMask a b c d H) (hs : Shell ε L s)
    (hC : 0 ≤ C) (hk : ∀ U, ∀ W ∈ Icc a b, away (shearB e) a b s.rho U →
      ‖radialKernel e j χ H n s U W‖ ≤ C * density s.rho U) :
    WholeBound (lost (shearB e) a b s (radialBand e j χ H n s)) (C*√(π*(b-a))) := by
  let E := {U | away (shearB e) a b s.rho U}
  have hm : MeasurableSet E :=
    (measurableSet_Icc.preimage (show Measurable (fun x : ℝ => 4-x) by fun_prop)).compl
  have hR := zero_lt_one.trans_le hs.R
  have hi : 0 < inputScale s := mul_pos (mul_pos hR (sq_pos_of_pos hs.q)) (sq_pos_of_pos hs.rho)
  have hc : Continuous (Function.uncurry (radialKernel e j χ H n s)) := by
    have hf := radial_continuous_low hp hb hd hε j n hχ hh hs
    have he : Function.uncurry (radialKernel e j χ H n s) =
        fun x : Plane => (√s.R:ℂ)*(√(inputScale s):ℂ)*
          Function.uncurry (radialBand e j χ H n s) (s.R*x.1,inputScale s*x.2) := by
      funext x
      exact radial_chart hR hs.q hs.rho e j n χ H x.1 x.2
    rw [he]
    exact continuous_const.mul (hf.comp (by fun_prop))
  have hj := kernel_estimate hp.input hs.rho hC hm hc (fun U hU W hW => hk U W hW hU)
  have hz (U W : ℝ) (hw : W ∉ Icc a b) :
      E.indicator (radialKernel e j χ H n s) U W = 0 := by
    by_cases hu : U ∈ E <;> simp [hu,radial_input_zero hh e j n χ s U W hw]
  apply (hj.whole (by positivity) hz).rescale hR hi
  intro U W
  have he : s.R*U ∈ exterior (shearB e) a b s ↔ U ∈ E := exterior_iff hR _
  by_cases hu : U ∈ E
  · rw [lost,indicator_of_mem hu,indicator_of_mem (he.mpr hu)]
    exact radial_chart hR hs.q hs.rho e j n χ H U W
  · rw [lost,indicator_of_notMem hu,indicator_of_notMem (mt he.mp hu)]
    simp

#print axioms exterior_iff
#print axioms radial_whole

end Defect
end Flandrin.OpposingTemporal.Stationary.Low
