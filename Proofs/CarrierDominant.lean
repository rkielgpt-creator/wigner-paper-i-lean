module
public import CarrierRaw
public import CarrierGaussianDisk

@[expose] public section

/-!
An integrable bound independent of the center variable on a small disk.
Removing the square root prefactor avoids any singularity at zero. Beyond
the decay threshold we use L ≥ π to compare the two Gaussian transforms.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Real Set Filter MeasureTheory

theorem rawH_entire {h : ℝ → ℂ} {L : ℝ} (hL : 0 < L) (hi : Integrable h) :
    Differentiable ℂ (rawH h L) := by
  have hn : ((√(L/π) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have he : rawH h L = (fun z => gaussianH h L z / ((√(L/π) : ℝ) : ℂ)) := by
    funext z
    rw [gaussianH,mul_div_cancel_left₀ _ hn]
    rfl
  rw [he]
  exact (gaussianH_differentiable hL hi).div_const _

theorem rawH_measurable {h : ℝ → ℂ} (hm : Measurable h) (z : ℂ) :
    Measurable (fun L => rawH h L z) := by
  have hk : Measurable (fun p : ℝ × ℝ => gaussianFactor p.1 z p.2 * h p.2) := by
    unfold gaussianFactor
    fun_prop
  exact (StronglyMeasurable.integral_prod_right
    (f:=fun L y => gaussianFactor L z y * h y) hk.stronglyMeasurable).measurable

theorem rawH_small {h : ℝ → ℂ} {L N : ℝ} (hi : Integrable h) (hL : 0 < L)
    (hl : L ≤ N) (z : ℂ) (hz : |z.im| ≤ 1) :
    ‖rawH h L z‖ ≤ (∫ y, ‖h y‖) * exp (3*N) := by
  have hs := pow_le_pow_left₀ (abs_nonneg z.im) hz 2
  rw [sq_abs] at hs
  have h3 : z.im^2+2*z.im ≤ 3 := by linarith only [hs,(abs_le.mp hz).2]
  have he : exp (L*(z.im^2+2*z.im)) ≤ exp (3*N) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left h3 hL.le,hl]
  rw [← integral_mul_const]
  change ‖∫ y, gaussianFactor L z y * h y‖ ≤ _
  apply norm_integral_le_of_norm_le (hi.norm.mul_const _)
  filter_upwards with y
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left ((gaussianFactor_le hL z y).trans he) (norm_nonneg _)

theorem rawH_le_normalized {L : ℝ} (hL : π ≤ L) (h : ℝ → ℂ) (z : ℂ) :
    ‖rawH h L z‖ ≤ ‖gaussianH h L z‖ := by
  have hs : 1 ≤ √(L/π) := one_le_sqrt.mpr ((one_le_div pi_pos).mpr hL)
  rw [gaussianH,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
  exact le_mul_of_one_le_left (norm_nonneg _) hs

theorem rawH_majorant {h : ℝ → ℂ} {c ρ x₀ D : ℝ}
    (hi : Integrable h) (hc : 0 < c) (hρ : ρ < 1)
    (hg : ∀ᶠ L : ℝ in atTop, ∀ z : ℂ, ‖z-(x₀:ℂ)‖ < ρ →
      ‖gaussianH h L z‖ ≤ D * exp (-(c/2)*L)) :
    ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
      ∀ L : ℝ, 0 < L → ∀ z : ℂ, ‖z-(x₀:ℂ)‖ < ρ → ‖rawH h L z‖ ≤ b L := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_ge_atTop π).and hg)
  let H := ∫ y : ℝ, ‖h y‖
  let M := max D (H * exp ((3+c/2)*N))
  have hint := integrableOn_exp_mul_Ioi (show -(c/2) < 0 by linarith) 0
  refine ⟨fun L => M*exp (-(c/2)*L),hint.const_mul M,?_⟩
  intro L hL z hz
  rcases le_total N L with hl|hl
  · obtain ⟨hp,hu⟩ := hN L hl
    exact (rawH_le_normalized hp h _ |>.trans (hu z hz)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  have hz' : |z.im| ≤ 1 := by
    have ha := (Complex.abs_im_le_norm (z-(x₀:ℂ))).trans (hz.le.trans hρ.le)
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using ha
  apply (rawH_small hi hL hl z hz').trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right D (H*exp ((3+c/2)*N)))
    (exp_pos (-(c/2)*L)).le)
  rw [mul_assoc,←exp_add]
  have h0 : 0 ≤ H := integral_nonneg fun y => norm_nonneg _
  apply mul_le_mul_of_nonneg_left _ h0
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hl hc.le]

#print axioms rawH_entire
#print axioms rawH_measurable
#print axioms rawH_majorant

end Wigner.NegativeCorrection
