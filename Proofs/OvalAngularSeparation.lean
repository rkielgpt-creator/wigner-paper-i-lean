module
public import OvalAngularCoordinates

@[expose] public section

/-! Uniform radial separation and a summable bound for differences of
Cauchy kernels under the boundary scaling t = θ + d x. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped NNReal Pointwise

private theorem angular_unit_chord {t θ : ℝ} (h : |t-θ| ≤ π) :
    2/π * |t-θ| ≤ ‖Complex.exp (t*Complex.I) - Complex.exp (θ*Complex.I)‖ := by
  have he : Complex.exp (t*Complex.I) - Complex.exp (θ*Complex.I) =
      (Complex.exp (Complex.I * ↑(t-θ)) - 1) * Complex.exp (θ*Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hi := Real.mul_abs_le_abs_sin (x := (t-θ)/2)
    (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hi
  linarith

private theorem angular_polar_separation {t θ m R : ℝ} (ht : |t-θ| ≤ π)
    (hm : 0 < m) (hR : 0 ≤ R) :
    |t-θ| * m ≤ π * ‖circleMap 0 m t - circleMap 0 R θ‖ := by
  have h1 := abs_norm_sub_norm_le (circleMap 0 m t) (circleMap 0 R θ)
  rw [norm_circleMap_zero, norm_circleMap_zero, abs_of_pos hm, abs_of_nonneg hR] at h1
  have h2 := dist_triangle (circleMap 0 m t) (circleMap 0 R θ) (circleMap 0 m θ)
  simp only [dist_eq_norm] at h2
  have he : ‖circleMap 0 R θ - circleMap 0 m θ‖ = |m-R| := by
    rw [circleMap_zero, circleMap_zero, ← sub_mul, ← Complex.ofReal_sub,
      norm_mul, Complex.norm_real, Real.norm_eq_abs,Complex.norm_exp_ofReal_mul_I,
      mul_one,abs_sub_comm]
  have hf : ‖circleMap 0 m t - circleMap 0 m θ‖ =
      m * ‖Complex.exp (t*Complex.I) - Complex.exp (θ*Complex.I)‖ := by
    rw [circleMap_zero,circleMap_zero,← mul_sub,norm_mul,Complex.norm_of_nonneg hm.le]
  rw [he,hf] at h2
  have hu := (mul_le_mul_of_nonneg_left (angular_unit_chord ht) hm.le).trans h2
  have hh : m*(2/π*|t-θ|) ≤ 2 * ‖circleMap 0 m t - circleMap 0 R θ‖ := by linarith
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ pi_pos] at hh
  linarith

variable {s : ℝ → ℝ} {l U : ℝ} {L : ℝ≥0}

/-- Uniform simultaneous control of angular and radial displacement from
a radial contour by planar distance, for a full period about every angle. -/
theorem radialMomentCurve_separation (hL : LipschitzWith L s) (hp : Function.Periodic s (2*π))
    (hl : 0 < l) (hb : ∀ t, s t ∈ Icc l U) (hd : ∀ᵐ t, DifferentiableAt ℝ s t) :
    ∃ B : ℝ, 0 < B ∧ ∀ θ t R : ℝ, |t-θ| ≤ π → 0 ≤ R →
      |t-θ| + |R - ‖radialMomentCurve s θ‖| ≤
        B * ‖radialMomentCurve s t - circleMap 0 R θ‖ := by
  let v := radialMomentCurve s
  obtain ⟨M,hM⟩ := (radialMomentCurve_regular hL hl hb hd).1
  obtain ⟨_,⟨a,rfl⟩,ha⟩ :=
    ((radialMomentCurve_periodic hp).compact_of_continuous (by positivity) hM.continuous).exists_isMinOn
      (range_nonempty v) continuous_norm.continuousOn
  have hv (t) : 0 < ‖v t‖ := radialMomentCurve_norm_pos (fun u => hl.trans_le (hb u).1) t
  have ha0 := hv a
  refine ⟨1 + (1 + (M : ℝ)) * (π / ‖v a‖), by positivity, fun θ t R ht hR => ?_⟩
  have hh : |t-θ| ≤ π/‖v a‖ * ‖v t - circleMap 0 R θ‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
    have hi := angular_polar_separation ht (hv t) hR
    rw [← radialMomentCurve_eq_circleMap s t] at hi
    exact (mul_le_mul_of_nonneg_left (ha (mem_range_self t)) (abs_nonneg _)).trans hi
  have h1 := abs_norm_sub_norm_le (v t) (circleMap 0 R θ)
  rw [norm_circleMap_zero, abs_of_nonneg hR, abs_sub_comm] at h1
  have h2 := (abs_norm_sub_norm_le (v t) (v θ)).trans (hM.norm_sub_le t θ)
  rw [Real.norm_eq_abs] at h2
  change |t-θ| + |R - ‖v θ‖| ≤ _ * ‖v t - circleMap 0 R θ‖
  linarith [abs_sub_le R ‖v t‖ ‖v θ‖,mul_le_mul_of_nonneg_left hh M.coe_nonneg]

#print axioms radialMomentCurve_separation

/-- Radial evaluation point at displacement a d from the contour. -/
def angularOffset (s : ℝ → ℝ) (θ d a : ℝ) : ℂ :=
  circleMap 0 (‖radialMomentCurve s θ‖ + a*d) θ

theorem angularOffset_gap (s : ℝ → ℝ) (θ d a b : ℝ) :
    ‖angularOffset s θ d a - angularOffset s θ d b‖ = |a-b| * |d| := by
  unfold angularOffset
  rw [circleMap_zero,circleMap_zero,← sub_mul,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp_ofReal_mul_I,mul_one,
    add_sub_add_left_eq_sub,← sub_mul,abs_mul]

/-- Uniform integrable bound for the rescaled kernel difference. Both
evaluation points may be outside, or they can lie on opposite sides. -/
theorem angular_kernel_difference (hL : LipschitzWith L s) (hp : Function.Periodic s (2*π))
    (hl : 0 < l) (hb : ∀ t, s t ∈ Icc l U) (hd : ∀ᵐ t, DifferentiableAt ℝ s t) :
    ∃ B : ℝ, 0 < B ∧ ∀ a b : ℝ, 1 ≤ |a| → 1 ≤ |b| →
      Integrable (fun x : ℝ => |a-b| * B^2 / (1+x^2)) ∧
      ∀ θ d x : ℝ, 0 < d → |d*x| ≤ π →
        0 ≤ ‖radialMomentCurve s θ‖ + a*d →
        0 ≤ ‖radialMomentCurve s θ‖ + b*d →
        ‖(d:ℂ) * ((radialMomentCurve s (θ+d*x) - angularOffset s θ d a)⁻¹ -
          (radialMomentCurve s (θ+d*x) - angularOffset s θ d b)⁻¹)‖ ≤
          |a-b| * B^2 / (1+x^2) := by
  obtain ⟨B,hB,hsep⟩ := radialMomentCurve_separation hL hp hl hb hd
  refine ⟨B,hB,fun a b ha hb' => ⟨?_,?_⟩⟩
  · simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (|a-b| * B^2)
  intro θ d x hd' hx haR hbR
  let T := fun c => radialMomentCurve s (θ+d*x) - angularOffset s θ d c
  have hh (c : ℝ) (hc : 1 ≤ |c|) (hcR : 0 ≤ ‖radialMomentCurve s θ‖ + c*d) :
      d * (1+|x|) ≤ B * ‖T c‖ := by
    have h := hsep θ (θ+d*x) _ (by simpa using hx) hcR
    rw [add_sub_cancel_left,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos hd'] at h
    exact le_trans (by linarith [le_mul_of_one_le_left hd'.le hc]) h
  have h1 := hh a ha haR
  have h2 := hh b hb' hbR
  have h3 : 0 < d * (1+|x|) := by positivity
  have h4 := pos_of_mul_pos_right (h3.trans_le h1) hB.le
  have h5 := pos_of_mul_pos_right (h3.trans_le h2) hB.le
  have h6 : d^2 * (1+x^2) ≤ B^2 * (‖T a‖ * ‖T b‖) := by
    calc
      _ ≤ d^2 * (1+|x|)^2 := mul_le_mul_of_nonneg_left
        (by nlinarith [abs_nonneg x, sq_abs x]) (sq_nonneg d)
      _ = (d * (1+|x|)) * (d * (1+|x|)) := by ring
      _ ≤ (B * ‖T a‖) * (B * ‖T b‖) :=
        mul_le_mul h1 h2 h3.le (by positivity)
      _ = _ := by ring
  have he : ‖T b - T a‖ = |a-b| * d := by
    unfold T
    rw [sub_sub_sub_cancel_left,angularOffset_gap,abs_of_pos hd']
  change ‖(d:ℂ) * ((T a)⁻¹ - (T b)⁻¹)‖ ≤ _
  rw [inv_sub_inv (norm_pos_iff.mp h4) (norm_pos_iff.mp h5),norm_mul,
    Complex.norm_of_nonneg hd'.le,norm_div,he,norm_mul,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact (show d * (|a-b| * d) * (1+x^2) = |a-b| * (d^2 * (1+x^2)) by ring).le.trans
    ((mul_le_mul_of_nonneg_left h6 (abs_nonneg _)).trans_eq (by ring))

#print axioms angular_kernel_difference
end Wigner.Oval
end
