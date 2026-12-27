module
public import GenericStripPhysical

@[expose] public section

/-! The perturbed radial vacuum bounds applied to the physical compression. -/
noncomputable section
namespace Wigner.Oval
open Real Set MeasureTheory Wigner.Fock Wigner.Strip.Generic

/-- A real Gamma coefficient and a weighted vacuum loss suffice to test
the actual positive spectral excess of the dilated perturbed body. -/
theorem HasRadialMask.generic_positive_excess {K : Set ℂ} {r : ℝ → ℝ}
    (hK : IsCompact K) (hc : Continuous r) (hper : Function.Periodic r (2*π))
    {k : ℕ} (hk : k ≠ 0) {T z η M : ℝ} (hT : 0 ≤ T)
    (hη : |z| ≤ η) (hr : ∀ t, 0 ≤ r t ∧ r t ≤ M)
    (hmask : HasRadialMask K (fun t => √T*(r t + z*cos ((k:ℝ)*t))))
    (hgap : (√2 ^ k / √(k.factorial : ℝ) * |angularGamma k r T z|)^2 >
      exp (2*T*M*η) * angularMean (fun t => exp (-(T*r t^2))) *
        (1 + √(volume.real K/(2*π)))) :
    0 < localizationExcess (h := 1) zero_lt_one hK := by
  let R := fun t => √T*(r t + z*cos ((k:ℝ)*t))
  have hRc : Continuous R := by unfold R; fun_prop
  have hRp : Function.Periodic R (2*π) := fun t => by
    unfold R
    have ha : cos ((k:ℝ)*(t+2*π)) = cos ((k:ℝ)*t) := by
      rw [mul_add, Real.cos_add_nat_mul_two_pi]
    rw [hper t, ha]
  have hRs (t : ℝ) : R t ^ 2 = T*(r t + z*cos ((k:ℝ)*t))^2 := by
    unfold R
    rw [mul_pow, sq_sqrt hT]
  have hcross := hmask.vacuum_cross_gamma hK hRc hRp hk
  change (∫ v in K, cross 1 v 0 k).re =
    -(√2 ^ k / √(k.factorial : ℝ)) *
      angularMean (fun t => cos ((k:ℝ)*t) * gammaTail k (R t^2)) at hcross
  simp_rw [hRs] at hcross
  change (∫ v in K, cross 1 v 0 k).re =
    -(√2 ^ k / √(k.factorial : ℝ)) * angularGamma k r T z at hcross
  have habs := Complex.abs_re_le_norm (∫ v in K, cross 1 v 0 k)
  rw [hcross, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ √2 ^ k / √(k.factorial : ℝ))] at habs
  have hnorm := pow_le_pow_left₀ (by positivity :
    0 ≤ √2 ^ k / √(k.factorial : ℝ) * |angularGamma k r T z|) habs 2
  have hloss := hmask.vacuum_loss_angular_mean hK hRc hRp
  have hbound : angularMean (fun t => exp (-(R t)^2)) ≤
      exp (2*T*M*η) * angularMean (fun t => exp (-(T*r t^2))) := by
    unfold angularMean
    rw [← mul_div_assoc, ← intervalIntegral.integral_const_mul]
    refine div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on two_pi_pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_) two_pi_pos.le
    intro t _
    have ha : -(z*cos ((k:ℝ)*t)) ≤ η := by
      apply (neg_le_abs _).trans
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans (by simpa)
    have hb : r t * (-(z*cos ((k:ℝ)*t))) ≤ M*η := calc
      _ ≤ r t*η := mul_le_mul_of_nonneg_left ha (hr t).1
      _ ≤ _ := mul_le_mul_of_nonneg_right (hr t).2 ((abs_nonneg _).trans hη)
    have hs : -(r t + z*cos ((k:ℝ)*t))^2 ≤ 2*M*η-r t^2 := by
      nlinarith only [hb,sq_nonneg (z*cos ((k:ℝ)*t))]
    rw [hRs, ← exp_add]
    exact exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hs hT])
  by_contra! hzero
  have hu := vacuum_compression hK hzero hk
  rw [add_zero, hloss] at hu
  exact hgap.not_ge (hnorm.trans (hu.trans
    (mul_le_mul_of_nonneg_right hbound (by positivity))))

#print axioms HasRadialMask.generic_positive_excess
end Wigner.Oval
