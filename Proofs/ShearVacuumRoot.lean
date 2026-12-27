module
public import ShearVacuumIntegral
@[expose] public section

/-! Determine the root, including the sign. Both Gaussian pivots are
in the open right half-plane, so their arguments add without a cut. -/
noncomputable section
namespace Flandrin.ShearVacuum
open MeasureTheory Complex
variable {a c s : ℂ} {b : ℝ}

theorem product_root (ha : 0 < a.re) (hc : 0 < c.re) :
    (a*c)^(1/2:ℂ) = a^(1/2:ℂ) * c^(1/2:ℂ) := by
  obtain ⟨ha₁,ha₂⟩ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  obtain ⟨hc₁,hc₂⟩ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hc))
  exact mul_cpow ⟨by linarith,by linarith⟩ _

theorem gaussRoot_mul (ha : 0 < a.re) :
    gaussRoot a * a^(1/2:ℂ) = (Real.pi:ℂ)^(1/2:ℂ) := by
  have hn : a ≠ 0 := by intro h; simp [h] at ha
  have hπ : 0 < (Real.pi/a : ℂ).re := by
    rw [div_re,ofReal_re,ofReal_im,zero_mul,zero_div,add_zero]
    exact div_pos (mul_pos Real.pi_pos ha) (normSq_pos.mpr hn)
  rw [gaussRoot,← product_root hπ ha,div_mul_cancel₀ _ hn]

def determinant (b : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (1+s)*(1+b*s)+(t:ℂ)^2/4

def moment (b : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (Real.pi:ℂ)⁻¹ * ∫ y, gaussianPair (1+s) (1+b*s) t y ∂volume.prod volume

theorem moment_root (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    moment b s t * determinant b s t ^ (1/2:ℂ) = 1 := by
  have ha : 0 < (1+s).re := by simp only [add_re,one_re]; positivity
  have hc : 0 < (1+b*s).re := by simp only [add_re,one_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]; positivity
  have hn : 1+b*s ≠ 0 := by intro h; simp [h] at hc
  have hd : determinant b s t = pivot (1+s) (1+b*s) t * (1+b*s) := by
    unfold determinant pivot
    rw [add_mul (1+s),← div_div,div_mul_cancel₀ _ hn]
  rw [moment,gaussianPair_integral ha hc,hd,product_root (pivot_pos ha hc t) hc,
    mul_assoc,mul_mul_mul_comm (gaussRoot _) (gaussRoot _),gaussRoot_mul (pivot_pos ha hc t),
    gaussRoot_mul hc,← sq,one_div,cpow_ofNat_inv_pow]
  exact inv_mul_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)

theorem moment_exact (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    moment b s t = determinant b s t ^ (-(1/2:ℂ)) := by
  rw [cpow_neg]
  exact eq_inv_of_mul_eq_one_left (moment_root hb hs t)

#print axioms moment_root
#print axioms moment_exact
end Flandrin.ShearVacuum
