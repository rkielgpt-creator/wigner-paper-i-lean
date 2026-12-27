module
public import OpposingSmallPacket
public import WignerOpposingTubeLowGaussianDot
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! Cartesian phase extraction in four real coordinates for the
actual damped Gaussian. No polar coordinate change is used. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Real Set Wigner.Opposing.Tube
open scoped RealInnerProductSpace SchwartzMap

abbrev Four := EuclideanSpace ℝ (Fin 4)

def coord (x : Four) : Fin 4 → ℝ := fun i => x i

def cartX (M : ℝ) (x : Four) := fun i => √M * coord x i
def cartY (M q : ℝ) (y : Four) := fun i => q * √M * coord y i

theorem coord_square (x : Four) : squareNorm (coord x) = ‖x‖^2 :=
  (EuclideanSpace.real_norm_sq_eq x).symm

theorem coord_scalar (x y : Four) : scalarProd (coord x) (coord y) = ⟪x,y⟫ := by
  simp [PiLp.inner_apply,coord,scalarProd,mul_comm]

variable {β M q z t : ℝ}

def damped (β M q z t : ℝ) (y x : Four) : ℂ :=
  Complex.exp (((M*q*z:ℝ):ℂ)*Complex.I +
    exponent β (frequency (1/M) (q*z)) t (cartX M x) (cartY M q y))

def residual (β M q z t : ℝ) (y x : Four) : ℂ :=
  lowResidualExponent β (coord x) (coord y) ((1/M)/q,((q,gamma β (q*z) t),z))

theorem undamped_cartesian (hb : 0 < β) (hM : 0 < M) (hq : 0 < q) (hz : 0 < z)
    (t : ℝ) (y x : Four) :
    exponent β (frequency 0 (q*z)) t (cartX M x) (cartY M q y) =
      ((M*q*(phase z (alpha β (q*z) t/q) (q*beta β (q*z) t)
        (gamma β (q*z) t) y x - z):ℝ):ℂ) * Complex.I := by
  have hx : squareNorm (cartX M x) = M*‖x‖^2 := by
    change squareNorm (fun i => √M * coord x i) = _
    rw [squareNorm_scale,Real.sq_sqrt hM.le,coord_square]
  have hy : squareNorm (cartY M q y) = q^2*M*‖y‖^2 := by
    change squareNorm (fun i => q * √M * coord y i) = _
    rw [squareNorm_scale,mul_pow,Real.sq_sqrt hM.le,coord_square]
  have hd : scalarProd (cartX M x) (cartY M q y) = q*M*⟪x,y⟫ := by
    change scalarProd (fun i => √M * coord x i) (fun i => q * √M * coord y i) = _
    rw [scalarProd_scale,show √M*(q*√M) = q*(√M)^2 by ring,
      Real.sq_sqrt hM.le,coord_scalar]
  obtain ⟨ha,hc,hg⟩ := undamped_coefficients hb.ne' (mul_pos hq hz).ne' t
  unfold exponent phase
  rw [ha,hc,hg,hx,hy,hd]
  conv_lhs => rw [← div_mul_cancel₀ (alpha β (q*z) t) hq.ne']
  push_cast
  ring

theorem damped_cartesian (hb : 0 < β) (hM : 0 < M) (hq : 0 < q) (hz : 0 < z)
    (ht : 0 < t) (y x : Four) :
    damped β M q z t y x =
      wave (M*q*phase z (alpha β (q*z) t/q) (q*beta β (q*z) t)
        (gamma β (q*z) t) y x) * Complex.exp (residual β M q z t y x) := by
  have hr : residual β M q z t y x =
      exponent β (frequency (1/M) (q*z)) t (cartX M x) (cartY M q y) -
      exponent β (frequency 0 (q*z)) t (cartX M x) (cartY M q y) :=
    low_residual_exponent_exact hb hM hq hz ht (coord x) (coord y)
  rw [damped,wave,← Complex.exp_add,hr,undamped_cartesian hb hM hq hz]
  congr 1
  push_cast
  ring

theorem column_damped (hb : 0 < β) (hM : 0 < M) (hq : 0 < q) (hz : 0 < z)
    (ht : 0 < t) (y : Four) {H : 𝓢(Four,ℂ)} {W : Four → ℂ}
    (hH : ∀ x, H x = Complex.exp (residual β M q z t y x) * W x) :
    ∀ᵐ x ∂volume,
      column z (alpha β (q*z) t/q) (q*beta β (q*z) t) (gamma β (q*z) t) (M*q) y H x =
        damped β M q z t y x * W x := by
  filter_upwards [(packet_lp z (alpha β (q*z) t/q) (q*beta β (q*z) t)
    (gamma β (q*z) t) (M*q) y H).coeFn_toLp] with x hx
  rw [column,hx,packet,hH,damped_cartesian hb hM hq hz ht]
  exact (mul_assoc _ _ _).symm

#print axioms undamped_cartesian
#print axioms damped_cartesian
#print axioms column_damped
end Flandrin.OpposingCutoff.Small
