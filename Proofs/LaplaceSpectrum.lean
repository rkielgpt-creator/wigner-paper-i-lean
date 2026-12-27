module
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Complex Real MeasureTheory Set ProbabilityTheory
open scoped FourierTransform NNReal
noncomputable section
def laplaceAbs (a x:ℝ) : ℂ := Real.exp (-a*|x|)
def cauchyFreq (a w:ℝ) : ℝ := 2*a/(a^2+(2*Real.pi*w)^2)
theorem cauchyFreq_pos {a:ℝ} (ha:0<a) (w:ℝ) : 0<cauchyFreq a w := by unfold cauchyFreq;positivity
theorem cauchyFreq_int {a:ℝ} (ha:0<a) : Integrable (cauchyFreq a) := by
  let g : ℝ≥0 := ⟨a/(2*Real.pi),by positivity⟩
  have h : cauchyFreq a=cauchyPDFReal 0 g := by
    funext x;unfold cauchyFreq cauchyPDFReal
    change 2*a/(a^2+(2*Real.pi*x)^2)=Real.pi⁻¹*(a/(2*Real.pi))*((x-0)^2+(a/(2*Real.pi))^2)⁻¹
    field_simp;ring
  rw [h];exact integrable_cauchyPDFReal _
theorem laplaceAbs_fourier {a:ℝ} (ha:0<a) (w:ℝ) : 𝓕 (laplaceAbs a) w=(cauchyFreq a w:ℂ) := by
  let J (x:ℝ) : ℂ := Complex.exp (↑(-2*Real.pi*(w*x))*I)*laplaceAbs a x
  let M : ℂ := -(2*Real.pi*w)*I
  have Jp {x:ℝ} (hx:0<x) : J x=Complex.exp ((M-a)*x) := by
    dsimp [J,laplaceAbs,M];rw [abs_of_pos hx,Complex.ofReal_exp,←Complex.exp_add];congr 1;push_cast;ring
  have Jn {x:ℝ} (hx:x≤0) : J x=Complex.exp ((M+a)*x) := by
    dsimp [J,laplaceAbs,M];rw [abs_of_nonpos hx,Complex.ofReal_exp,←Complex.exp_add];congr 1;push_cast;ring
  have hp : (M-a).re<0 := by dsimp [M];simp;linarith
  have hn : 0<(M+a).re := by dsimp [M];simp;linarith
  have jap : J=ᵐ[volume.restrict (Ioi 0)] (fun x:ℝ=>Complex.exp ((M-a)*x)) := (ae_restrict_mem measurableSet_Ioi).mono fun x hx=>Jp hx
  have jan : J=ᵐ[volume.restrict (Iic 0)] (fun x:ℝ=>Complex.exp ((M+a)*x)) := (ae_restrict_mem measurableSet_Iic).mono fun x hx=>Jn hx
  have hi : Integrable J := by
    rw [←integrableOn_univ,←union_compl_self (Ioi (0:ℝ)),compl_Ioi,integrableOn_union]
    exact ⟨(integrableOn_exp_mul_complex_Ioi hp 0).congr jap.symm,(integrableOn_exp_mul_complex_Iic hn 0).congr jan.symm⟩
  rw [Real.fourier_eq']
  change (∫x,J x)=_
  rw [←integral_add_compl measurableSet_Ioi hi,compl_Ioi,integral_congr_ae jap,integral_congr_ae jan,integral_exp_mul_complex_Ioi hp,integral_exp_mul_complex_Iic hn]
  simp only [ofReal_zero,mul_zero,Complex.exp_zero]
  have hp0 : M-a≠0 := fun h=> by rw [h] at hp;simpa using hp
  have hn0 : M+a≠0 := fun h=> by rw [h] at hn;simpa using hn
  have hd : (((a^2+(2*Real.pi*w)^2:ℝ):ℂ))≠0 := by exact_mod_cast (show a^2+(2*Real.pi*w)^2≠0 by positivity)
  unfold cauchyFreq;push_cast
  push_cast at hd
  apply (eq_div_iff hd).mpr
  field_simp [hp0,hn0];dsimp [M];ring_nf;simp [Complex.I_sq] <;> ring
#print axioms laplaceAbs_fourier
end
end Flandrin