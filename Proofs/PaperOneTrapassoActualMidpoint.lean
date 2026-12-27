module
public import WignerMarginal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Literal physical h=1 midpoint Fourier inversion for graph cutoff

Independent exact convention transfer for Trapasso, arXiv:2612.40076v1,
Proposition 3.2, using the current Wigner project `wigner_fourier`,
`schwartzSlice_eq` and actual Schwartz-space Fourier inversion.
Here t=x-y is the output-coordinate minus input-coordinate offset.
The cross Wigner transform is first-linear, so its inverse Fourier
identity below has u(m−t/2) and conj v(m+t/2), and the physical
Fourier phase exp(−ipt). The scalar change p=π ξ in the project's
formula is performed explicitly, including cancellation of the
prefactor. This prevents a sign or 2π error in the subsequent graph
kernel representation. Neither the singular-kernel limit nor the
uniform convex graph operator bound is asserted.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Real MeasureTheory FourierTransform Wigner.Fock
open scoped SchwartzMap ComplexConjugate

/-- Exact physical momentum inverse Fourier formula at arbitrary midpoint
and separation, not only the zero-separation marginal. -/
theorem actualWigner_midpoint_inverse_dot (u v : 𝓢(ℝ,ℂ)) (m t : ℝ) :
    (∫ p : ℝ, Complex.exp (((-(p*t):ℝ):ℂ)*Complex.I) * wigner 1 u v m p) =
      u (m-t/2) * conj (v (m+t/2)) := by
  let G := schwartzSlice u v m
  let F : ℝ → ℂ := fun r =>
    Complex.exp (((-Real.pi*r*t:ℝ):ℂ)*Complex.I) * (𝓕 G) r
  have hw (p : ℝ) :
      wigner 1 u v m p = (Real.pi:ℂ)⁻¹ * (𝓕 G) (p/Real.pi) := by
    rw [wigner_fourier (h:=1) one_pos,mul_one,SchwartzMap.fourier_coe,
      show (G : ℝ → ℂ) = correlation u v m from schwartzSlice_eq u v m]
  have hF (p : ℝ) :
      Complex.exp (((-(p*t):ℝ):ℂ)*Complex.I) * wigner 1 u v m p =
        (Real.pi:ℂ)⁻¹ * F (p/Real.pi) := by
    rw [hw]
    unfold F
    rw [show -Real.pi*(p/Real.pi)*t = -(p*t) by field_simp [Real.pi_ne_zero]]
    ring
  have hchange : (∫ p : ℝ, Complex.exp (((-(p*t):ℝ):ℂ)*Complex.I) * wigner 1 u v m p) =
      ∫ r : ℝ, F r := by
    simp_rw [hF]
    rw [integral_const_mul,Measure.integral_comp_div F Real.pi,
      abs_of_pos Real.pi_pos,Complex.real_smul,← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),one_mul]
  have hi := congrArg (fun a : 𝓢(ℝ,ℂ) => a (-t/2))
    (FourierTransform.fourierInv_fourier_eq (F:=𝓢(ℝ,ℂ)) G)
  have hp (r : ℝ) : 2*Real.pi*(r*(-t/2)) = -Real.pi*r*t := by ring
  have hinv : (∫ r : ℝ, F r) = G (-t/2) := by
    simpa only [SchwartzMap.fourierInv_coe,Real.fourierInv_eq',Real.inner_apply,
      hp,smul_eq_mul,F] using hi
  rw [hchange,hinv]
  have hG : G (-t/2) = correlation u v m (-t/2) :=
    congrFun (schwartzSlice_eq u v m) _
  rw [hG,correlation,
    show m+(-t/2)=m-t/2 by ring,show m-(-t/2)=m+t/2 by ring]

/-- Exact physical momentum form of Trapasso's truncated graph kernel. -/
def physicalGraphKernelDot (f : ℝ → ℝ) (ε x y : ℝ) : ℂ :=
  if ε < |x-y| then
    Complex.exp ((((x-y)*f ((x+y)/2):ℝ):ℂ)*Complex.I) /
      (2*(Real.pi:ℂ)*Complex.I*((x-y:ℝ):ℂ))
  else 0

/-- Original frequency ξ convention from Proposition 3.2. -/
def frequencyGraphKernelDot (γ : ℝ → ℝ) (ε x y : ℝ) : ℂ :=
  if ε < |x-y| then
    Complex.exp (((2*Real.pi*(x-y)*γ ((x+y)/2):ℝ):ℂ)*Complex.I) /
      (2*(Real.pi:ℂ)*Complex.I*((x-y:ℝ):ℂ))
  else 0

/-- The exact convention change is γ=f/(2π); denominator and truncation
are unaffected. No approximate or rescaled threshold is substituted. -/
theorem physicalGraphKernel_eq_frequency_dot (f : ℝ → ℝ) (ε x y : ℝ) :
    physicalGraphKernelDot f ε x y =
      frequencyGraphKernelDot (fun m => f m/(2*Real.pi)) ε x y := by
  have he : 2*Real.pi*(x-y)*(f ((x+y)/2)/(2*Real.pi)) =
      (x-y)*f ((x+y)/2) := by field_simp [Real.pi_ne_zero]
  simp only [physicalGraphKernelDot,frequencyGraphKernelDot,he]

#print axioms actualWigner_midpoint_inverse_dot
#print axioms physicalGraphKernel_eq_frequency_dot
end Wigner.PaperOneTrapasso
