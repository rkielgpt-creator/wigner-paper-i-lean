module
public import WignerMarginal

@[expose] public section

/-! Coordinate multiplication for Wigner transforms of Schwartz waves. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology FourierTransform
open scoped ComplexConjugate SchwartzMap

def timesPosition (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x) f

def waveDerivative (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ f

theorem timesPosition_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : timesPosition f x = (x:ℂ)*f x := by
  rw [timesPosition, SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id',
    Complex.real_smul]

theorem waveDerivative_eq (f : 𝓢(ℝ, ℂ)) : ⇑(waveDerivative f) = deriv (⇑f) := by
  funext x
  exact SchwartzMap.derivCLM_apply ℂ f x

theorem schwartzSlice_pos (f g : 𝓢(ℝ, ℂ)) (q : ℝ) :
    schwartzSlice (timesPosition f) g q + schwartzSlice f (timesPosition g) q =
      (2*(q:ℂ)) • schwartzSlice f g q := by
  ext1 x
  simp only [add_apply, smul_apply, schwartzSlice_eq, correlation,
    timesPosition_apply, map_mul, Complex.conj_ofReal, smul_eq_mul]
  push_cast
  ring

theorem schwartzSlice_deriv (f g : 𝓢(ℝ, ℂ)) (q : ℝ) :
    schwartzSlice (waveDerivative f) g q - schwartzSlice f (waveDerivative g) q =
      waveDerivative (schwartzSlice f g q) := by
  ext1 y
  have hf := (f.differentiable (q+y)).hasDerivAt.scomp y ((hasDerivAt_id' y).const_add q)
  have hg := (g.differentiable (q-y)).hasDerivAt.scomp y ((hasDerivAt_id' y).const_sub q)
  have hd := hf.fun_mul (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hg)
  simp only [sub_apply, waveDerivative_eq, schwartzSlice_eq, correlation]
  refine (hd.deriv.trans ?_).symm
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, one_smul,
    neg_smul, map_neg]
  ring

theorem wigner_slice {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) (q p : ℝ) :
    wigner h f g q p = ((π*h:ℝ):ℂ)⁻¹ * 𝓕 (schwartzSlice f g q) (p/(π*h)) := by
  rw [wigner_fourier hh, SchwartzMap.fourier_coe, schwartzSlice_eq]

theorem wigner_position {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) (q p : ℝ) :
    wigner h (timesPosition f) g q p + wigner h f (timesPosition g) q p =
      2*(q:ℂ)*wigner h f g q p := by
  have he := congrArg (fun u : 𝓢(ℝ, ℂ) => 𝓕 u (p/(π*h))) (schwartzSlice_pos f g q)
  simp only [FourierTransform.fourier_add, fourier_smul, add_apply, smul_apply,
    smul_eq_mul] at he
  simp only [wigner_slice hh]
  rw [← mul_add, he]
  ring

theorem fourier_waveDerivative (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (waveDerivative f) ξ = (2*(π:ℂ)*Complex.I*ξ) * 𝓕 f ξ := by
  have hi : Integrable (deriv (⇑f)) := by rw [← waveDerivative_eq]; exact (waveDerivative f).integrable
  rw [SchwartzMap.fourier_coe, waveDerivative_eq, Real.fourier_deriv f.integrable f.differentiable hi,
    SchwartzMap.fourier_coe]
  rfl

theorem wigner_momentum {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) (q p : ℝ) :
    wigner h (waveDerivative f) g q p - wigner h f (waveDerivative g) q p =
      (2*(π:ℂ)*Complex.I*((p/(π*h):ℝ):ℂ))*wigner h f g q p := by
  have he := congrArg (fun u : 𝓢(ℝ, ℂ) => 𝓕 u (p/(π*h))) (schwartzSlice_deriv f g q)
  simp only [fourier_sub, sub_apply, fourier_waveDerivative] at he
  simp only [wigner_slice hh]
  rw [← mul_sub, he]
  ring

#print axioms wigner_position
#print axioms wigner_momentum
end Wigner.Fock
