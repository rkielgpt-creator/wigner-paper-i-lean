module
public import Vacuum

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Finset
open scoped ComplexConjugate BigOperators
noncomputable section
/-- Real squeezed exponential with explicit coefficient; this primitive is unnormalized. -/
def squeezeG (k a x:ℝ) : ℂ := (k*Real.exp (-a*x^2/2):ℝ)
def squeezePhase (a c q p:ℝ) : ℂ :=
  (-(2*a*c*q^2+2*p^2)/(a+c):ℝ)+I*(2*(a-c)*q*p/(a+c):ℝ)
theorem squeeze_wigner (k l a c q p:ℝ) (ha:0<a) (hc:0<c) :
    wigner1 (squeezeG k a) (squeezeG l c) q p =
    ((k*l/(2*Real.pi)*Real.sqrt (8*Real.pi/(a+c)):ℝ):ℂ)*Complex.exp (squeezePhase a c q p) := by
  let A : ℂ := -((a:ℂ)+c)/8
  let B : ℂ := -((a:ℂ)-c)*q/2-I*p
  let C : ℂ := -((a:ℂ)+c)*q^2/2
  have hA : A.re<0 := by dsimp [A]; simp; linarith
  have hAC : (a:ℂ)+c≠0 := by exact_mod_cast (show a+c≠0 by positivity)
  have h (u:ℝ) : Complex.exp (-(I*u*p))*squeezeG k a (q+u/2)*conj (squeezeG l c (q-u/2)) =
      ((k*l:ℝ):ℂ)*Complex.exp (A*(u:ℂ)^2+B*u+C) := by
    simp only [squeezeG,Complex.conj_ofReal]
    simp only [Complex.ofReal_mul,Complex.ofReal_exp]
    rw [show ∀ x y z K L:ℂ,x*(K*y)*(L*z)=(K*L)*(x*y*z) by intros;ring]
    rw [←Complex.exp_add,←Complex.exp_add]
    congr 2; dsimp [A,B,C];push_cast;ring
  unfold wigner1
  simp_rw [h]
  rw [integral_const_mul,integral_cexp_quadratic hA]
  have hp : (Real.pi:ℂ) / (-A)=((8*Real.pi/(a+c):ℝ):ℂ) := by
    dsimp [A];push_cast;field_simp
  rw [hp,real_half_power (by positivity)]
  have he : C-B^2/(4*A)=squeezePhase a c q p := by
    unfold squeezePhase;dsimp [A,B,C];push_cast
    field_simp [hAC];ring_nf;simp [Complex.I_sq] <;> ring
  rw [he]
  push_cast;ring
#print axioms squeeze_wigner
end
end Flandrin