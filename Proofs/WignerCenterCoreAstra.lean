module
public import WignerCenterLowSplitAstra
public import OpposingSmallKernel

@[expose] public section
/-! Literal phase and damping extraction from the four-dimensional
Cartesian shear kernel and the exact low central Gaussian splitting. -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Set Real OpposingCutoff OpposingCutoff.Small
open Wigner.Opposing.Tube hiding alpha beta
open scoped RealInnerProductSpace ComplexConjugate

theorem four_dim : Module.finrank ℝ Four = 4 := by simp [Four]

def X (σ : ℝ) (x : Four) : Four := √σ • x
def Y (σ m : ℝ) (y : Four) : Four := (√σ/m) • y

theorem scaled_norms {σ : ℝ} (hσ : 0 < σ) (m : ℝ) (x y : Four) :
    ‖X σ x‖^2 = σ*‖x‖^2 ∧ ‖Y σ m y‖^2 = σ/m^2*‖y‖^2 ∧
    ⟪X σ x,Y σ m y⟫ = σ/m*⟪x,y⟫ := by
  simp only [X,Y,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,Real.sq_sqrt hσ.le,
    real_inner_smul_left,real_inner_smul_right]
  rw [← mul_assoc,div_mul_eq_mul_div,← sq,Real.sq_sqrt hσ.le]; simp

theorem core_parts {b σ τ m : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hτ : 0 < τ)
    (hm : 0 < m) (h : ℝ) (x y : Four) :
    let p := params b σ τ h m
    let x' := X σ x
    let y' := Y σ m y
    let e := exponent b (frequency σ τ) (time b σ τ h) (coord x) (coord y)
    e.re = -(left b p*‖x'‖^2 + right b p*‖y'‖^2 + 2*cross b p*⟪x',y'⟫) ∧
    e.im = outPhase b σ τ h m*‖x‖^2 - inPhase b σ τ h m*‖y‖^2 +
      errC b p/2 * ‖x'+y'‖^2 := by
  intro p x' y' e
  obtain ⟨hA,hB,hC⟩ := damping_parameters hb hσ hτ hm h
  obtain ⟨ha,hb',hc⟩ := phases hb hσ hτ hm h
  obtain ⟨hx,hy,hxy⟩ := scaled_norms hσ m x y
  simp only [e,exponent,coord_square,coord_scalar,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,hA,hB,hC,ha,hb',hc,
    x',y',norm_add_sq_real,hx,hy,hxy,p,outPhase,inPhase]
  constructor <;> ring

def chirp (k d : ℝ) (x : Four) : ℂ :=
  Complex.exp (-((k:ℂ) - d*Complex.I) * (↑‖x‖:ℂ)^2)

def lowX (b k : ℝ) (p : Params) (x y : Four) :=
  √(remA b k p) • (x + slope b k p • y)
def lowY (b k : ℝ) (p : Params) (y : Four) := √(remB b k p) • y

theorem split_real {b k : ℝ} {p : Params} (hb : 0 < b) (hk : k ≤ 1/32)
    (hrem : 0 ≤ remB b k p) (x y : Four) :
    left b p*‖x‖^2 + right b p*‖y‖^2 + 2*cross b p*⟪x,y⟫ =
      k*(‖x‖^2+‖y‖^2) + k*‖x+y‖^2 + ‖lowX b k p x y‖^2 + ‖lowY b k p y‖^2 := by
  rw [rem_identity hb hk]
  simp only [lowX,lowY,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (remA_pos hb hk p).le, Real.sq_sqrt hrem, norm_add_sq_real,real_inner_smul_right]
  ring

theorem split_exp {r s k d a c : ℝ} {x y u v w : Four} {e : ℂ}
    (hr : e.re = -(r*‖x‖^2 + s*‖y‖^2 + k*‖u‖^2 + ‖v‖^2 + ‖w‖^2))
    (hi : e.im = a*‖x‖^2 - c*‖y‖^2 + d*‖u‖^2) :
    Complex.exp e = gaussian r a 0 x * conj (gaussian s c 0 y) *
      chirp k d u * chirp 1 0 v * chirp 1 0 w := by
  unfold gaussian chirp
  simp only [inner_zero_left,← Complex.exp_conj,map_mul,map_neg,map_sub,map_pow,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add, Complex.ofReal_zero, mul_zero,
    zero_mul,add_zero,sub_zero]
  apply congrArg Complex.exp
  simp only [← Complex.ofReal_pow]
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,hr,hi] <;> ring

theorem low_core {b σ τ k h : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hτ : 0 < τ)
    (hk : k ≤ 1/32) (hrem : 0 ≤ remB b k (params b σ τ h τ)) (x y : Four) :
    let p := params b σ τ h τ
    let x' := X σ x
    let y' := Y σ τ y
    Complex.exp (exponent b (frequency σ τ) (time b σ τ h) (coord x) (coord y)) =
      gaussian (k*σ) (outPhase b σ τ h τ) 0 x * conj (gaussian (k*σ/τ^2) (inPhase b σ τ h τ) 0 y) *
      chirp k (errC b p/2) (x'+y') * chirp 1 0 (lowX b k p x' y') * chirp 1 0 (lowY b k p y') := by
  intro p x' y'
  obtain ⟨hr,hi⟩ := core_parts hb hσ hτ hτ h x y
  apply split_exp _ hi
  obtain ⟨hx,hy,_⟩ := scaled_norms hσ τ x y
  rw [hr,split_real hb hk hrem, hx, hy]
  unfold x' y' p
  ring

end Flandrin.OpposingCenter.Pure
