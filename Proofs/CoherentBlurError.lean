module
public import CoherentHeatMoments
public import CoherentGlobalError

@[expose] public section

/-! The uniform physical operator comparison before the collar estimate in bp:localization. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Wigner.Fock Wigner.Strip.Interior
open scoped ComplexConjugate

/-- Two applications of the mean value bound. No angular derivative is needed. -/
theorem symmetric_difference_le {j : ℝ → ℝ} {B : ℝ}
    (hd : Differentiable ℝ j) (hd' : Differentiable ℝ (deriv j))
    (hb : ∀ x, |deriv (deriv j) x| ≤ B) (s t : ℝ) :
    |j (s+t) + j (s-t) - 2 * j s| ≤ B * t^2 := by
  have hder (x : ℝ) : HasDerivAt (fun y => j (y+t) - j y)
      (deriv j (x+t) - deriv j x) x := by
    have hu := (hd (x+t)).hasDerivAt.comp x ((hasDerivAt_id x).add_const t)
    rw [mul_one] at hu
    exact hu.sub (hd x).hasDerivAt
  have hbound (x : ℝ) : ‖deriv j (x+t) - deriv j x‖ ≤ B * |t| := by
    simpa only [add_sub_cancel_left, Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le (f := deriv j)
        (fun y _ => hd' y) (fun y _ => by rw [Real.norm_eq_abs]; exact hb y)
        (mem_univ x) (mem_univ (x+t))
  have H := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hder x).hasDerivWithinAt) (fun x _ => hbound x)
    (mem_univ (s-t)) (mem_univ s)
  rw [sub_add_cancel, sub_sub_cancel, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_assoc, ← sq, sq_abs] at H
  rwa [show j (s+t) + j (s-t) - 2 * j s = (j (s+t)-j s) - (j s - j (s-t)) by ring]

variable {h : ℝ} (hh : 0 < h)

include hh in
/-- Symmetrize the error before taking absolute values to retain second-order cancellation. -/
theorem blur_error_of_symmetric_difference {j : ℝ → ℝ} {M B : ℝ}
    (hj : Measurable j) (hb : ∀ x, |j x| ≤ M) (s : ℝ)
    (hs : ∀ t, |j (s+t) + j (s-t) - 2 * j s| ≤ B * t^2) :
    |j s - blur h j s| ≤ B * h / 4 := by
  let F := fun t => heat h t * j (s-t)
  have hi : Integrable F := blur_integrable hh hj hb s
  have he : (∫ t, heat h t * (j (s+t) + j (s-t) - 2 * j s)) =
      2 * (blur h j s - j s) := by
    calc
      _ = ∫ t, F (-t) + F t - heat h t * (2 * j s) := by
        apply integral_congr_ae
        filter_upwards with t
        simp only [F, heat, neg_sq, sub_neg_eq_add, mul_add, mul_sub]
      _ = _ := by
        have hsum : Integrable (fun t => F (-t) + F t) := hi.comp_neg.add hi
        rw [integral_sub hsum ((heat_integrable hh).mul_const _),
          integral_add hi.comp_neg hi, integral_neg_eq_self F, integral_mul_const, heat_mass hh]
        change blur h j s + blur h j s - 1 * (2 * j s) = _
        ring
  have hle : ‖∫ t, heat h t * (j (s+t) + j (s-t) - 2 * j s)‖ ≤
      ∫ t : ℝ, B * (t^2 * heat h t) := by
    apply norm_integral_le_of_norm_le ((heat_moment_integrable hh 2).const_mul B)
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heat_pos hh t)]
    exact (mul_le_mul_of_nonneg_left (hs t) (heat_pos hh t).le).trans_eq (by ring)
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_sub_comm, integral_const_mul, heat_second_moment hh] at hle
  linarith

include hh in
theorem blur_error_le {j : ℝ → ℝ} {M B : ℝ}
    (hb : ∀ x, |j x| ≤ M) (hd : Differentiable ℝ j) (hd' : Differentiable ℝ (deriv j))
    (hB : ∀ x, |deriv (deriv j) x| ≤ B) (s : ℝ) :
    |j s - blur h j s| ≤ B * h / 4 :=
  blur_error_of_symmetric_difference hh hd.continuous.measurable hb s
    (symmetric_difference_le hd hd' hB s)

theorem direction_product_integrable {w : ℝ × ℝ → ℂ} {M : ℝ}
    (hw : Measurable w) (hM : ∀ p, ‖w p‖ ≤ M) (t : ℝ) (f g : WaveSpace) :
    Integrable (fun x => w (t,x) * (f x * conj (g x))) := by
  have hi := L2.integrable_inner (𝕜 := ℂ) g f
  simp only [RCLike.inner_apply] at hi
  exact hi.bdd_mul (hw.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun x => hM (t,x))

/-- The weak physical angular average respects bounded symbol subtraction. -/
theorem averageOp_sub {w v : ℝ × ℝ → ℂ} {M N D : ℝ}
    (hw : Measurable w) (hM : ∀ p, ‖w p‖ ≤ M)
    (hv : Measurable v) (hN : ∀ p, ‖v p‖ ≤ N)
    (hD : ∀ p, ‖(w - v) p‖ ≤ D) :
    averageOp hw hM hh - averageOp hv hN hh = averageOp (hw.sub hv) hD hh := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  change inner ℂ g (averageOp hw hM hh f - averageOp hv hN hh f) = _
  rw [inner_sub_right, averageOp_inner, averageOp_inner,
    averageOp_inner, ← mul_sub, ← integral_sub (direction_integrable hw hM hh f g)
      (direction_integrable hv hN hh f g)]
  apply congrArg (fun x : ℂ => (2 * (π:ℂ))⁻¹ * x)
  apply integral_congr_ae
  filter_upwards with t
  simp only [directionOp, ridgeOperator_inner, Pi.sub_apply, sub_mul]
  exact (integral_sub (direction_product_integrable hw hM t _ _)
    (direction_product_integrable hv hN t _ _)).symm

variable {j : ℝ × ℝ → ℝ} {M B : ℝ} (hj : Measurable j) (hb : ∀ p, |j p| ≤ M)

/-- For each positive physical scale, no loss in the averaging step. -/
theorem ovalError_norm_of_symmetric_difference
    (hs : ∀ θ s t, |j (θ,s+t) + j (θ,s-t) - 2 * j (θ,s)| ≤ B * t^2) :
    ‖ovalError hh hj hb‖ ≤ B * h / 4 := by
  have hD (p : ℝ × ℝ) : ‖(Complex.ofReal ∘ j - blurredSymbol h j) p‖ ≤ B * h / 4 := by
    rw [Pi.sub_apply, Function.comp_apply, blurredSymbol, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact blur_error_of_symmetric_difference hh
      (hj.comp (measurable_const.prodMk measurable_id)) (fun x => hb (p.1,x)) p.2 (hs p.1 p.2)
  rw [ovalError, ovalCorrection, trimmedOp, averageOp_sub hh _ _ _ _ hD]
  exact averageOp_norm _ _ _

/-- A uniform bound on the second line derivatives gives the global norm estimate
for the actual averaged correction minus its coherent compression. -/
theorem ovalError_norm_le
    (hd : ∀ θ, Differentiable ℝ (fun x => j (θ,x)))
    (hd' : ∀ θ, Differentiable ℝ (deriv (fun x => j (θ,x))))
    (hB : ∀ θ x, |deriv (deriv (fun y => j (θ,y))) x| ≤ B) :
    ‖ovalError hh hj hb‖ ≤ B * h / 4 :=
  ovalError_norm_of_symmetric_difference hh hj hb
    (fun θ => symmetric_difference_le (hd θ) (hd' θ) (hB θ))

/-- The remaining localized input is the coherent column bound on the chosen set. -/
theorem ovalCorrection_globalerror_of_deriv
    (hd : ∀ θ, Differentiable ℝ (fun x => j (θ,x)))
    (hd' : ∀ θ, Differentiable ℝ (deriv (fun x => j (θ,x))))
    (hB : ∀ θ x, |deriv (deriv (fun y => j (θ,y))) x| ≤ B)
    {S : Set ℂ} (hS : MeasurableSet S) (hfin : coherentMeasure h S < ⊤)
    {e : ℝ} (he : 0 ≤ e)
    (hcol : ∀ z ∈ S, ‖ovalError hh hj hb (coherentState hh z)‖ ≤ e) (f : WaveSpace) :
    (∫ z, (meanRidge j z).re * ‖coherentV hh f z‖^2 ∂coherentMeasure h) -
      (B * h / 4) * (∫ z in Sᶜ, ‖coherentV hh f z‖^2 ∂coherentMeasure h) -
      2 * (e * √((coherentMeasure h).real S)) * ‖f‖^2
      ≤ (inner ℂ f (ovalCorrection hh hj hb f)).re :=
  ovalCorrection_globalerror hh hj hb hS hfin he (ovalError_norm_le hh hj hb hd hd' hB) hcol f

#print axioms symmetric_difference_le
#print axioms blur_error_le
#print axioms averageOp_sub
#print axioms ovalError_norm_le
#print axioms ovalCorrection_globalerror_of_deriv
end Wigner.Oval
