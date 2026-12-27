module
public import OvalFlatGaussianPair

@[expose] public section

/-!
# Explicit real tail for the scaled carrier integral

OUR-ADAPTATION of Ryan Kielhorn's Wigner project, Paper I, `unbounded.tex`
lines 304–309. We use Account 5's pointwise `flatGaussianPair_real_bound`
and integrate a tangent-line bound on each Gaussian tail.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Real Filter Set Topology MeasureTheory Wigner.Oval

variable {F : ℂ → ℂ} {σ A l d : ℝ}

private theorem carrierGaussian_integrable (hσ : 0 < σ) :
    Integrable (fun v : ℝ => exp (-(v^2)/σ^2)) := by
  convert integrable_exp_neg_mul_sq (show 0 < 1/σ^2 by positivity) using 1
  funext v
  congr 1
  ring

/-- Integrating the exponential tangent bound on each of the two tails. -/
theorem carrierGaussian_tail (hσ : 0 < σ) (hA : 0 < A) :
    (∫ v in {v : ℝ | A < |v|}, exp (-(v^2)/σ^2)) ≤
      (σ^2/A) * exp (-(A^2)/σ^2) := by
  let g := fun v : ℝ => exp (-(v^2)/σ^2)
  have hg : Integrable g := carrierGaussian_integrable hσ
  let a := -(2*A/σ^2)
  have ha : a < 0 := by unfold a; exact neg_neg_of_pos (by positivity)
  have hright : (∫ v in Ioi A, g v) ≤ σ^2/(2*A) * exp (-(A^2)/σ^2) := by
    calc
      _ ≤ ∫ v in Ioi A, exp (A^2/σ^2) * exp (a*v) := by
        refine setIntegral_mono_on hg.integrableOn
          ((integrableOn_exp_mul_Ioi ha A).const_mul _) measurableSet_Ioi ?_
        intro v _
        rw [← exp_add]
        apply exp_le_exp.mpr
        unfold a
        field_simp
        nlinarith only [sq_nonneg (v-A)]
      _ = _ := by
        rw [integral_const_mul, integral_exp_mul_Ioi ha]
        have he : exp (-(A^2)/σ^2) = exp (A^2/σ^2) * exp (a*A) := by
          rw [← exp_add]
          congr 1
          unfold a
          ring
        rw [he]
        unfold a
        field_simp
  have hleft : (∫ v in Iic (-A), g v) = ∫ v in Ioi A, g v := by
    rw [← integral_comp_neg_Ioi A g]
    simp only [g, neg_sq]
  calc
    _ ≤ ∫ v in Iic (-A) ∪ Ioi A, g v := by
      refine setIntegral_mono_set hg.integrableOn (ae_of_all _ fun v => (exp_pos _).le) ?_
      refine ae_of_all _ fun v hv => ?_
      change A < |v| at hv
      rcases lt_abs.mp hv with h | h
      · exact Or.inr h
      · exact Or.inl (lt_neg.mp h).le
    _ = (∫ v in Ioi A, g v) + (∫ v in Ioi A, g v) := by
      rw [setIntegral_union (Iic_disjoint_Ioi (by linarith : -A ≤ A))
        measurableSet_Ioi hg.integrableOn hg.integrableOn, hleft]
    _ ≤ _ := (add_le_add hright hright).trans_eq (by ring)

/-- The sum of the two absolute contributions with the actual packet
prefactor. Here `v = q - x`. The bound holds for every positive cutoff. -/
theorem scaled_centeredCarrier_tail_bound (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0) (x : ℝ) (hl : 0 < l) (d : ℝ)
    (hσ : 0 < σ) (hA : 0 < A) :
    (π*σ)⁻¹ * (∫ v in {v : ℝ | A < |v|},
      ‖flatGaussianPair (fun z => F (x+z)) l d σ v‖) ≤
      (A*√π)⁻¹ * exp (-(A^2-d^2-l^2)/σ^2) := by
  have hG : Differentiable ℂ (fun z : ℂ => F (x+z)) :=
    hF.comp (differentiable_const _ |>.add differentiable_id)
  have hreal (v : ℝ) : (F ((x : ℂ)+v)).im = 0 := by
    rw [← Complex.ofReal_add]
    exact hr (x+v)
  let C := exp ((d^2+l^2)/σ^2) * (√π/σ)
  have hC : 0 ≤ C := by unfold C; positivity
  have hb : (∫ v in {v : ℝ | A < |v|}, ‖flatGaussianPair (fun z => F (x+z)) l d σ v‖) ≤
      ∫ v in {v : ℝ | A < |v|}, C * exp (-(v^2)/σ^2) := by
    refine integral_mono (integrable_flatGaussianPair hG hreal hl hσ d).norm.integrableOn
      ((carrierGaussian_integrable hσ).const_mul C).integrableOn ?_
    intro v
    apply (flatGaussianPair_real_bound (F := fun z => F (x+z)) hreal hσ l d v).trans_eq
    dsimp only [C]
    rw [mul_right_comm _ (√π/σ), ← exp_add]
    congr 2
    ring
  rw [integral_const_mul] at hb
  have hb' := hb.trans (mul_le_mul_of_nonneg_left (carrierGaussian_tail hσ hA) hC)
  apply (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ (π*σ)⁻¹)).trans_eq
  have he : exp (-(A^2-d^2-l^2)/σ^2) =
      exp ((d^2+l^2)/σ^2) * exp (-(A^2)/σ^2) := by
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  unfold C
  have hp := Real.pi_pos
  have hs := Real.sqrt_pos.mpr hp
  field_simp
  rw [Real.sq_sqrt hp.le]

/-- Every cutoff allowed in the manuscript makes the absolute real tails
vanish as the Gaussian width decreases to zero. -/
theorem tendsto_scaled_centeredCarrier_tail (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0) (x : ℝ) (hl : 0 < l) (hA : √(d^2+l^2) < A) :
    Tendsto (fun σ : ℝ => (π*σ)⁻¹ * (∫ v in {v : ℝ | A < |v|},
      ‖flatGaussianPair (fun z => F (x+z)) l d σ v‖)) (𝓝[>] 0) (𝓝 0) := by
  have hAp := (Real.sqrt_nonneg _).trans_lt hA
  have hu : 0 < A^2-d^2-l^2 := by linarith only [(Real.sqrt_lt' hAp).mp hA]
  have hp : Tendsto (fun σ : ℝ => (σ⁻¹)^2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero
  have he : Tendsto (fun σ : ℝ => (A*√π)⁻¹ * exp (-(A^2-d^2-l^2)/σ^2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, inv_pow, div_eq_mul_inv, mul_zero] using
      (Real.tendsto_exp_atBot.comp
        (hp.const_mul_atTop_of_neg (neg_neg_of_pos hu))).const_mul (A*√π)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hs : 0 < σ := hσ
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact scaled_centeredCarrier_tail_bound hF hr x hl d hσ hAp

#print axioms carrierGaussian_tail
#print axioms scaled_centeredCarrier_tail_bound
#print axioms tendsto_scaled_centeredCarrier_tail
end Wigner.NegativeCorrection
