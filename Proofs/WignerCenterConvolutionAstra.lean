module
public import WignerCenterLocalizationAstra

@[expose] public section
/-! A continuous alternative to translated lattice cells. This exact
complex Gaussian convolution separates the factor depending on x+y
into a pair of equal-width windows centered at z and −z. -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Real GaussianFourier OpposingCutoff OpposingCutoff.Small
open scoped RealInnerProductSpace ComplexConjugate

def convFactor (r d : ℝ) : ℂ := (width (4*r) (4*d) / π)^2

theorem chirp_eq (r d : ℝ) (x : Four) :
    chirp r d x = (taper r x:ℂ) * wave (d*‖x‖^2) := by
  rw [chirp,wave,taper, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem chirp_norm (r d : ℝ) (x : Four) : ‖chirp r d x‖ = taper r x := by
  rw [chirp_eq,norm_mul,Complex.norm_of_nonneg (taper_pos r x).le,norm_wave,mul_one]

theorem chirp_pair (r d : ℝ) (x y z : Four) :
    chirp (2*r) (2*d) (x-z) * chirp (2*r) (2*d) (y+z) =
      chirp r d (x+y) * chirp (4*r) (4*d) (z - (1/2:ℝ) • (x-y)) := by
  have h : 2*(‖x-z‖^2 + ‖y+z‖^2) = ‖x+y‖^2 + 4*‖z - (1/2:ℝ) • (x-y)‖^2 := by
    simp only [norm_sub_sq_real,norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      real_inner_smul_right,inner_sub_right]
    rw [real_inner_comm z x,real_inner_comm z y]; ring
  unfold chirp
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  have h' := congrArg Complex.ofReal h
  push_cast at h' ⊢
  linear_combination (-((r:ℂ)-d*Complex.I)) * h'

theorem chirp_convolution {r : ℝ} (hr : 0 < r) (d : ℝ) (x y : Four) :
    chirp r d (x+y) = convFactor r d *
      ∫ z, chirp (2*r) (2*d) (x-z) * chirp (2*r) (2*d) (y+z) := by
  simp_rw [chirp_pair]
  rw [integral_const_mul,integral_sub_right_eq_self (chirp (4*r) (4*d))]
  have hi : (∫ z : Four, chirp (4*r) (4*d) z) = ((π:ℂ) / width (4*r) (4*d))^2 := by
    change (∫ z : Four, Complex.exp (-width (4*r) (4*d) * (↑‖z‖:ℂ)^2)) = _
    rw [integral_cexp_neg_mul_sq_norm (width_pos (by positivity) (4*d)),four_dim,
      show (↑(4:ℕ)/2:ℂ) = (2:ℂ) by norm_num,Complex.cpow_ofNat]
  rw [hi,convFactor]
  have hw := width_ne (show 0 < 4*r by positivity) (4*d)
  field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero]

theorem highFactor_bound {r d H : ℝ} (_hr : 0 < r) (hd : |d| ≤ 2*r*H) :
    ‖convFactor r d‖ ≤ (4*r)^2 * (1+(2*H)^2)/π^2 := by
  rw [convFactor,norm_pow,norm_div,Complex.norm_of_nonneg pi_pos.le,div_pow,
    ← Complex.normSq_eq_norm_sq,width_sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have he := pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [sq_abs] at he
  nlinarith only [he]

theorem shift_taper {r : ℝ} (hr : 0 < r) (f : H4) (z : Four) :
    Integrable (fun x => taper (2*r) (x-z) * ‖f x‖^2) ∧
    (∫ x, taper (2*r) (x-z) * ‖f x‖^2) = ‖localData hr f z‖^2 := by
  constructor
  · have hf := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
    refine hf.bdd_mul (by unfold taper; fun_prop) (ae_of_all _ fun x => ?_) (c:=1)
    rw [Real.norm_eq_abs,abs_of_pos (taper_pos _ _),taper,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  · rw [← integral_add_right_eq_self (fun x => taper (2*r) (x-z) * ‖f x‖^2) z]
    simp only [add_sub_cancel_right,localData_norm hr]

def localSum {r : ℝ} (hr : 0 < r) (f g : H4) (z : Four) :=
  ‖localData hr f (-z)‖^2 + ‖localData hr g z‖^2

theorem localSum_integral {r : ℝ} (hr : 0 < r) (f g : H4) :
    Integrable (localSum hr f g) ∧
      (∫ z, localSum hr f g z) = π^2/(2*r)^2 * (‖f‖^2+‖g‖^2) := by
  obtain ⟨hf,hf'⟩ := localData_mass hr f
  obtain ⟨hg,hg'⟩ := localData_mass hr g
  have hf₁ : Integrable (fun z => ‖localData hr f (-z)‖^2) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hf
  refine ⟨hf₁.add hg,?_⟩
  unfold localSum
  rw [integral_add hf₁ hg,integral_neg_eq_self (fun z => ‖localData hr f z‖^2),hf',hg',mul_add]

def cover (r : ℝ) (f g : H4) (z : Four) (p : Four × Four) : ℝ :=
  (taper (2*r) (p.1- -z)*‖f p.1‖^2) * taper (2*r) (p.2-z) +
  taper (2*r) (p.1- -z) * (taper (2*r) (p.2-z)*‖g p.2‖^2)

theorem cover_fiber {r : ℝ} (hr : 0 < r) (f g : H4) (z : Four) :
    Integrable (cover r f g z) (volume : Measure (Four × Four)) ∧
      (∫ p : Four × Four, cover r f g z p) = π^2/(2*r)^2 * localSum hr f g z := by
  have hi := taper_int (show 0 < 2*r by positivity)
  obtain ⟨hf,hf'⟩ := shift_taper hr f (-z)
  obtain ⟨hg,hg'⟩ := shift_taper hr g z
  have h₁ := hf.mul_prod (hi.comp_sub_right z)
  have h₂ := (hi.comp_sub_right (-z)).mul_prod hg
  refine ⟨h₁.add h₂,?_⟩
  unfold cover localSum
  rw [Measure.volume_eq_prod,integral_add h₁ h₂]
  rw [integral_prod_mul (fun x => taper (2*r) (x- -z)*‖f x‖^2) (fun x => taper (2*r) (x-z)),
    integral_prod_mul (fun x => taper (2*r) (x- -z)) (fun x => taper (2*r) (x-z)*‖g x‖^2),
    hf',hg',integral_sub_right_eq_self (taper (2*r)) z,integral_sub_right_eq_self (taper (2*r)) (-z),
    taper_mass (by positivity)]
  ring

theorem cover_integrable {r : ℝ} (hr : 0 < r) (f g : H4) :
    Integrable (Function.uncurry (cover r f g))
      (volume.prod (volume : Measure (Four × Four))) := by
  have hm : Measurable (Function.uncurry (cover r f g)) := by
    have hf := (Lp.stronglyMeasurable f).measurable
    have hg := (Lp.stronglyMeasurable g).measurable
    unfold Function.uncurry cover taper; fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun z => (cover_fiber hr f g z).1,?_⟩
  have hn (z : Four) (p : Four × Four) : 0 ≤ cover r f g z p := by
    unfold cover taper; positivity
  simp only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (hn _ _),(cover_fiber hr f g _).2]
  exact (localSum_integral hr f g).1.const_mul _

end Flandrin.OpposingCenter.Pure
