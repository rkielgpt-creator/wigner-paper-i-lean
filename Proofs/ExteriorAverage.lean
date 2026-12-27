module
public import ExteriorQuadrature
public import RidgeAssembly

@[expose] public section

/-! The exterior estimate with exact angular averaging on physical waves. -/
noncomputable section
namespace Wigner.Oval
open MeasureTheory Set Real Wigner.Fock Wigner.Strip.Interior

def blurredSymbol (h : ℝ) (j : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  blur h (fun x => j (p.1,x)) p.2

theorem blurred_measurable {j : ℝ × ℝ → ℝ} (hj : Measurable j) (h : ℝ) :
    Measurable (blurredSymbol h j) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => heat h p.2 * j (p.1.1,p.1.2-p.2)) := by
    unfold heat
    fun_prop
  exact Complex.continuous_ofReal.measurable.comp (StronglyMeasurable.integral_prod_right (ν := volume)
    (f := fun p : ℝ × ℝ => fun t => heat h t * j (p.1,p.2-t))
    hm.stronglyMeasurable).measurable

variable {j : ℝ × ℝ → ℝ} {h M : ℝ} (hh : 0 < h) (hj : Measurable j)
  (hb : ∀ p, |j p| ≤ M)

include hh hj hb in
theorem blurred_bound (p : ℝ × ℝ) : ‖blurredSymbol h j p‖ ≤ M := by
  rw [blurredSymbol, Complex.norm_real, Real.norm_eq_abs]
  exact blur_abs hh (hj.comp (measurable_const.prodMk measurable_id)) (fun x => hb (p.1,x)) p.2

def trimmedOp := averageOp (blurred_measurable hj h) (blurred_bound hh hj hb) hh

theorem trimmed_direction (θ : ℝ) (f : WaveSpace) :
    (inner ℂ f (directionOp (blurred_measurable hj h) (blurred_bound hh hj hb) hh θ f)).re =
      ∫ s, blur h (fun x => j (θ,x)) s * ‖oscillatorRotation hh θ f s‖^2 := by
  rw [directionOp, ridgeOperator_inner]
  refine congrArg Complex.re ?_ |>.trans (Complex.ofReal_re _)
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with s
  rw [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  rfl

def lineForm (α : ℝ × ℝ → ℝ) (f : WaveSpace) (θ : ℝ) :=
  ∫ s, α (θ,s) * ‖oscillatorRotation hh θ f s‖^2

theorem exterior_average {α v : ℝ × ℝ → ℝ} {d η B : ℝ}
    (hd : 0 < d) (hη : 2*d ≤ η) (hB : 0 ≤ B) (hdB : B*d ≤ 1/4)
    (hv : ∀ θ x y, v (θ,y) ≤ v (θ,x) + |x-y|)
    (hl : ∀ θ x y, j (θ,y) ≤ j (θ,x) + B*|x-y|)
    (hz : ∀ p, v p ≤ η → j p = 0)
    (ha : ∀ p, 0 ≤ α p) (hr : ∀ p, d < v p → j p + 1/4 ≤ α p)
    (f : WaveSpace)
    (hi : ∀ θ, Integrable (fun s => α (θ,s) * ‖oscillatorRotation hh θ f s‖^2))
    (ht : Integrable (lineForm hh α f) (volume.restrict (Ioo (-π) π))) :
    (inner ℂ f (trimmedOp hh hj hb f)).re ≤
      (2*π)⁻¹ * (∫ θ in Ioo (-π) π, lineForm hh α f θ) +
        M * √2 * exp (-(d^2/2)/h) * ‖f‖^2 := by
  let e := M * √2 * exp (-(d^2/2)/h) * ‖f‖^2
  have hc : Integrable (fun _ : ℝ => e) (volume.restrict (Ioo (-π) π)) := integrable_const _
  have hu := direction_integrable (blurred_measurable hj h) (blurred_bound hh hj hb) hh f f
  have hcmp := integral_mono hu.re (ht.add hc) (by
    intro θ
    change (inner ℂ f (directionOp (blurred_measurable hj h) (blurred_bound hh hj hb) hh θ f)).re ≤ lineForm hh α f θ + e
    rw [trimmed_direction hh hj hb]
    exact exterior_wave (j := fun x => j (θ,x)) (α := fun x => α (θ,x))
      (v := fun x => v (θ,x)) hh hd hη hB hdB
      (hj.comp (measurable_const.prodMk measurable_id)) (fun x => hb (θ,x))
      (hv θ) (hl θ) (fun x => hz (θ,x)) (fun x => ha (θ,x)) (fun x => hr (θ,x)) θ f (hi θ))
  simp only [Pi.add_apply] at hcmp
  rw [integral_re hu, integral_add ht hc, setIntegral_const, Real.volume_real_Ioo,
    max_eq_left (by linarith [pi_pos]), show π - -π = 2 * π by ring, smul_eq_mul] at hcmp
  rw [trimmedOp, averageOp_inner, show (2 * (π:ℂ))⁻¹ = ↑((2*π:ℝ)⁻¹) by push_cast; rfl,
    Complex.re_ofReal_mul]
  refine (mul_le_mul_of_nonneg_left hcmp (show 0 ≤ (2*π)⁻¹ by positivity)).trans_eq ?_
  rw [mul_add, inv_mul_cancel_left₀ (by positivity : (2*π:ℝ) ≠ 0)]

#print axioms exterior_average
end Wigner.Oval
