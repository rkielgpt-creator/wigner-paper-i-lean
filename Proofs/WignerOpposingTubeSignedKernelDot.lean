module
public import WignerOpposingTubeCoordinatesDot

@[expose] public section

/-! Actual signed Gaussian kernel and principal Δ^{j/2} branch
symmetries of supplement §6.1. These are pointwise identities, prior to
the Hilbert-space conjugation/transpose of the integral operator. -/
noncomputable section
namespace Wigner.Opposing.Tube
open scoped ComplexConjugate BigOperators

theorem tube_uMinus_neg (t:ℝ):uMinus (-t)=uPlus t := by
  unfold uMinus uPlus
  ring

theorem tube_uPlus_neg (t:ℝ):uPlus (-t)=uMinus t := by
  unfold uMinus uPlus
  ring

theorem tube_coeff_neg_t (b:ℝ) (s:ℂ) (t:ℝ) :
    coeffA b s (-t)=coeffB b s t ∧
    coeffB b s (-t)=coeffA b s t ∧
    coeffC b s (-t)=coeffC b s t := by
  unfold coeffA coeffB coeffC
  simp only [tube_uMinus_neg,tube_uPlus_neg]
  constructor
  · trivial
  constructor
  · trivial
  · rw [mul_comm (uPlus t) (uMinus t)]

theorem tube_scalarProd_comm (x y:Fin 4→ℝ):scalarProd x y=scalarProd y x := by
  unfold scalarProd
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem tube_gaussianKernel_transpose (b:ℝ) (s:ℂ) (t:ℝ) (x y:Fin 4→ℝ) :
    gaussianKernel b s (-t) x y=gaussianKernel b s t y x := by
  obtain ⟨ha,hb,hc⟩:=tube_coeff_neg_t b s t
  unfold gaussianKernel exponent
  rw [ha,hb,hc,tube_scalarProd_comm x y]
  have he : -coeffB b s t*(squareNorm x:ℂ)-coeffA b s t*(squareNorm y:ℂ)+
      coeffC b s t*(scalarProd y x:ℂ) =
      -coeffA b s t*(squareNorm y:ℂ)-coeffB b s t*(squareNorm x:ℂ)+
      coeffC b s t*(scalarProd y x:ℂ) := by ring
  rw [he]

theorem tube_frequency_conj (σ τ:ℝ):
    frequency σ (-τ)=conj (frequency σ τ) := by
  unfold frequency
  simp [map_add,map_mul]
  <;> ring

theorem tube_delta_conj (b σ τ t:ℝ):
    delta b (frequency σ (-τ)) t=conj (delta b (frequency σ τ) t) := by
  rw [tube_frequency_conj]
  norm_num [Complex.conj_ofNat,delta,map_add,map_mul,map_div₀,map_pow]

theorem tube_denominator_conj (e σ τ t:ℝ):
    denominator e (frequency σ (-τ)) t=conj (denominator e (frequency σ τ) t) := by
  rw [tube_frequency_conj]
  simp [denominator,map_add,map_mul,map_pow]

theorem tube_gaussianKernel_conj (b σ τ t:ℝ) (x y:Fin 4→ℝ):
    gaussianKernel b (frequency σ (-τ)) t x y=
      conj (gaussianKernel b (frequency σ τ) t x y) := by
  rw [tube_frequency_conj]
  unfold gaussianKernel exponent coeffA coeffB coeffC
  norm_num [Complex.conj_ofNat,map_mul,map_sub,map_add,map_neg,map_inv₀,map_div₀,map_zpow,←Complex.exp_conj]

/-- The continued square root has no negative-real-branch ambiguity
for σ≥0, b>0: for τ≠0 the imaginary part is nonzero, and at τ=0
the real part is strictly positive. This resolves the actual phase
conjugation, not just a modulus identity. -/
theorem tube_delta_arg_ne_pi {b σ τ t:ℝ} (hb:0<b) (hσ:0≤σ):
    (delta b (frequency σ τ) t).arg≠Real.pi := by
  intro h
  obtain ⟨hre,him⟩:=Complex.arg_eq_pi_iff.mp h
  rw [delta_im] at him
  have hpos:0<1+b+2*b*σ:=by positivity
  have ht:τ=0 := (mul_eq_zero.mp him).resolve_right hpos.ne'
  rw [ht,delta_re] at hre
  simp only [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,sub_zero] at hre
  have h:0<1+(1+b)*σ+b*σ^2+t^2/4:=by positivity
  linarith

theorem tube_weight_conj {e σ τ t R:ℝ} (hσ:0≤σ) (j:ℕ):
    tubeWeight e σ (-τ) t R j=conj (tubeWeight e σ τ t R j) := by
  have hb:0<shearB e := by unfold shearB; positivity
  have harg:=tube_delta_arg_ne_pi hb hσ (τ:=τ) (t:=t)
  unfold tubeWeight
  rw [tube_delta_conj,tube_denominator_conj,tube_frequency_conj,
    Complex.conj_cpow _ _ harg]
  norm_num [Complex.conj_ofNat,map_mul,map_div₀,←Complex.exp_conj]

theorem tube_weight_even_t (e σ τ t R:ℝ) (j:ℕ):
    tubeWeight e σ τ (-t) R j=tubeWeight e σ τ t R j := by
  unfold tubeWeight delta denominator
  simp only [Complex.ofReal_neg,neg_sq]

/-- The actual weighted four-dimensional kernel in the signed tube.
Changing t is literal kernel transpose, and changing τ is literal
complex conjugation, including the original Δ^{j/2} branch. -/
def tubeWeightedGaussianKernel (e σ τ t R:ℝ) (j:ℕ) (x y:Fin 4→ℝ):ℂ :=
  tubeWeight e σ τ t R j * gaussianKernel (shearB e) (frequency σ τ) t x y

theorem tube_weighted_gaussian_transpose (e σ τ t R:ℝ) (j:ℕ) (x y:Fin 4→ℝ):
    tubeWeightedGaussianKernel e σ τ (-t) R j x y =
      tubeWeightedGaussianKernel e σ τ t R j y x := by
  unfold tubeWeightedGaussianKernel
  rw [tube_weight_even_t,tube_gaussianKernel_transpose]

theorem tube_weighted_gaussian_conj {e σ τ t R:ℝ} (hσ:0≤σ)
    (j:ℕ) (x y:Fin 4→ℝ):
    tubeWeightedGaussianKernel e σ (-τ) t R j x y =
      conj (tubeWeightedGaussianKernel e σ τ t R j x y) := by
  unfold tubeWeightedGaussianKernel
  rw [tube_weight_conj hσ,tube_gaussianKernel_conj,map_mul]

#print axioms tube_gaussianKernel_transpose
#print axioms tube_gaussianKernel_conj
#print axioms tube_delta_arg_ne_pi
#print axioms tube_weight_conj
#print axioms tube_weighted_gaussian_transpose
#print axioms tube_weighted_gaussian_conj
end Wigner.Opposing.Tube
