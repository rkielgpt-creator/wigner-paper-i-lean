module
public import LaplaceSpectrum

@[expose] public section
namespace Flandrin
open Complex Real MeasureTheory Set Filter
open scoped FourierTransform
noncomputable section
theorem laplaceAbs_integrable {a:ℝ} (ha:0<a) : Integrable (laplaceAbs a) := by
  rw [←integrableOn_univ,←union_compl_self (Ioi (0:ℝ)),compl_Ioi,integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_complex_Ioi (a:=-(a:ℂ)) (by simpa using neg_lt_zero.mpr ha) 0).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    change (0:ℝ)<x at hx
    simp [laplaceAbs,abs_of_pos hx,Complex.ofReal_exp]
  · apply (integrableOn_exp_mul_complex_Iic (a:=(a:ℂ)) (by simpa using ha) 0).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Iic] with x hx
    change x≤(0:ℝ) at hx
    simp [laplaceAbs,abs_of_nonpos hx,Complex.ofReal_exp]
theorem cauchy_representation {a:ℝ} (ha:0<a) (T:ℝ) :
   (Real.exp (-a*|T|):ℂ) = ∫w:ℝ, Complex.exp (↑(2*Real.pi*(T*w))*I)*(cauchyFreq a w:ℂ) := by
  have he : 𝓕 (laplaceAbs a)=(fun w=> (cauchyFreq a w:ℂ)) := funext (laplaceAbs_fourier ha)
  have hf : Integrable (𝓕 (laplaceAbs a)) := by rw [he];exact (cauchyFreq_int ha).ofReal
  have hC : Continuous (laplaceAbs a) := by unfold laplaceAbs;fun_prop
  have H:=(laplaceAbs_integrable ha).fourierInv_fourier_eq hf (hC.continuousAt (x:=T))
  rw [he,Real.fourierInv_eq'] at H
  exact H.symm
#print axioms cauchy_representation
end
end Flandrin