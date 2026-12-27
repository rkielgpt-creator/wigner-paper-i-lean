module
public import WignerCenterTranslatedPairAstra

@[expose] public section
/-! Resolving the exact high central kernel into one convolution and
one Fourier integral. The first damping form is the complex Gaussian
in x+y, and the second remains a nonnegative real Gaussian. -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Real OpposingCutoff OpposingCutoff.Small
open Wigner.Opposing.Tube hiding alpha beta
open scoped RealInnerProductSpace ComplexConjugate

def highRest (a c u v : ℝ) (x y : Four) : ℂ :=
  wave (a*‖x‖^2 - c*‖y‖^2) * chirp 1 0 (u • x - v • y)

def highU (b σ : ℝ) (p : Params) := √(σ/den b p)*U p
def highV (b σ : ℝ) (p : Params) := √(σ/den b p)*V p
def highD (b σ : ℝ) (p : Params) := σ*(errC b p/2)

theorem highRest_cont (a c u v : ℝ) :
    Continuous (Function.uncurry (highRest a c u v)) := by
  unfold Function.uncurry highRest wave chirp; fun_prop

theorem highRest_norm (a c u v : ℝ) (x y : Four) : ‖highRest a c u v x y‖ ≤ 1 := by
  rw [highRest,norm_mul,norm_wave,one_mul,chirp_norm,taper,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

theorem high_damping {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) (p : Params)
    (hm : p.1 = 1) (x y : Four) :
    left b p*‖X σ x‖^2 + right b p*‖Y σ 1 y‖^2 + 2*cross b p*⟪X σ x,Y σ 1 y⟫ =
      σ/4*‖x+y‖^2 + ‖highU b σ p • x - highV b σ p • y‖^2 := by
  obtain ⟨hx,hy,hxy⟩ := scaled_norms hσ 1 x y
  unfold left right cross highU highV
  rw [hx,hy,hxy,hm,norm_add_sq_real,norm_sub_sq_real,norm_smul,norm_smul,
    real_inner_smul_left,real_inner_smul_right]
  have h := Real.sq_sqrt (div_pos hσ (den_pos hb p)).le
  simp only [mul_pow,Real.norm_eq_abs,sq_abs,h]
  have hh : ∀ u v a : ℝ, √(σ/den b p)*v*(√(σ/den b p)*u*a) = σ/den b p * (u*v*a) := by
    intro u v a
    linear_combination (u*v*a)*h
  rw [hh]; ring

theorem high_core {b σ τ : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hτ : 0 < τ) (h : ℝ) :
    let p := params b σ τ h 1
    core b σ τ (time b σ τ h) = fun x y =>
      chirp (σ/4) (highD b σ p) (x+y) * highRest (outPhase b σ τ h 1)
        (inPhase b σ τ h 1) (highU b σ p) (highV b σ p) x y := by
  intro p
  funext x y
  obtain ⟨hr,hi⟩ := core_parts hb hσ hτ zero_lt_one h x y
  rw [high_damping hb hσ p rfl] at hr
  have he : ‖X σ x + Y σ 1 y‖^2 = σ*‖x+y‖^2 := by
    unfold X Y
    rw [div_one,← smul_add,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hσ.le]
  rw [he] at hi
  unfold core highRest chirp wave highD
  rw [← Complex.exp_add,← Complex.exp_add]
  apply congrArg Complex.exp
  simp only [← Complex.ofReal_pow]
  unfold p at *
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,hr,hi] <;> ring

def highOutLinear (a u : ℝ) (z ξ : Four) := (2*a) • z + (2*u) • ξ
def highInLinear (c v : ℝ) (z ξ : Four) := (-2*c) • z + (2*v) • ξ
def highWeight (a c u v : ℝ) (z ξ : Four) :=
  fourierWeight 1 0 ξ * wave ((a-c)*‖z‖^2 + 2*(u+v)*⟪ξ,z⟫)

theorem highWeight_bound (a c u v : ℝ) (z ξ : Four) :
    ‖highWeight a c u v z ξ‖ ≤ major 1 0 ξ := by
  rw [highWeight,norm_mul,norm_wave,mul_one]
  exact fourier_bound zero_lt_one (abs_zero (α:=ℝ)).le _

theorem highWeight_int (a c u v : ℝ) (z : Four) : Integrable (highWeight a c u v z) := by
  refine (major_integrable zero_lt_one 0).mono' ?_ (ae_of_all _ (highWeight_bound a c u v z))
  unfold highWeight wave fourierWeight; fun_prop

theorem high_phase (r d a c u v : ℝ) (z ξ x y : Four) :
    highWeight a c u v z ξ *
      (packet r (a+2*d) (highOutLinear a u z ξ) x *
        conj (packet r (c-2*d) (highInLinear c v z ξ) y)) =
    (((r*r:ℝ):ℂ) * (chirp r (2*d) x * chirp r (2*d) y *
      wave (a*‖x+z‖^2 - c*‖y+ -z‖^2))) *
      (fourierWeight 1 0 ξ * wave (2*⟪ξ,u • (x+z) - v • (y+ -z)⟫)) := by
  have hp :
      (a-c)*‖z‖^2 + 2*(u+v)*⟪ξ,z⟫ +
      ((a+2*d)*‖x‖^2 - (c-2*d)*‖y‖^2 +
        (⟪highOutLinear a u z ξ,x⟫-⟪highInLinear c v z ξ,y⟫)) =
      2*d*‖x‖^2 + 2*d*‖y‖^2 + (a*‖x+z‖^2 - c*‖y+ -z‖^2) +
        2*⟪ξ,u • (x+z) - v • (y+ -z)⟫ := by
    simp only [norm_add_sq_real,norm_neg,highOutLinear,highInLinear,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,inner_neg_right,inner_sub_right]
    rw [real_inner_comm z x,real_inner_comm z y]
    ring
  have hw := congrArg wave hp
  simp only [wave_add,sub_eq_add_neg] at hw
  simp only [highWeight,packet_product,gaussian_eq,map_mul,Complex.conj_ofReal,conj_wave,
    inner_zero_left,add_zero,chirp_eq,taper,sub_eq_add_neg,wave_add]
  linear_combination ((r*r:ℝ):ℂ) * fourierWeight 1 0 ξ *
    (↑(Real.exp (-r*‖x‖^2)):ℂ) * (↑(Real.exp (-r*‖y‖^2)):ℂ) * hw

theorem high_packet_kernel (r d a c u v : ℝ) (z x y : Four) :
    (∫ ξ, highWeight a c u v z ξ *
      (packet r (a+2*d) (highOutLinear a u z ξ) x *
        conj (packet r (c-2*d) (highInLinear c v z ξ) y))) =
    ((r*r:ℝ):ℂ) * frameKernel r d (highRest a c u v) z x y := by
  simp_rw [high_phase]
  rw [integral_const_mul, fourier_identity zero_lt_one]
  unfold frameKernel highRest
  ring

theorem local_high_formula {r : ℝ} (hr : 0 < r) (d a c u v : ℝ) (z : Four) (f g : H4) :
    form f g (frameKernel r d (highRest a c u v) z) =
      ((r*r:ℝ):ℂ)⁻¹ * ∫ ξ, highWeight a c u v z ξ *
        (inner ℂ (vec r (c-2*d) (highInLinear c v z ξ)) f *
         inner ℂ g (vec r (a+2*d) (highOutLinear a u z ξ))) := by
  have ho : Continuous (highOutLinear a u z) := by unfold highOutLinear; fun_prop
  have hi : Continuous (highInLinear c v z) := by unfold highInLinear; fun_prop
  rw [← packetPair_exchange hr hr f g _ _ (highWeight_int a c u v z) ho hi]
  simp_rw [high_packet_kernel]
  rw [form_smul,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (mul_pos hr hr).ne')]

end Flandrin.OpposingCenter.Pure
