module
public import AngularChord

@[expose] public section

/-! The actual correction and pointwise lower comparison in bp:split. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Metric Wigner.Fock

def stripError (R δ ε : ℝ) : ℝ :=
  ((δ + 2 * R) * ε + R ^ 2 / π * (ε / δ * 2)) / δ

def cutGamma (R : ℝ) (a b : ℝ → ℝ) (g : ℝ → ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  if |p.2| ≤ R then interiorF (g p.1) (a p.1) (b p.1) p.2 else 0

def tailMask (r : ℝ) (p : ℝ × ℝ) : ℂ := if r < |p.2| then 1 else 0

variable {r R δ ε t : ℝ} {K V W : Set ℂ} {a b : ℝ → ℝ} {g : ℝ → ℂ → ℂ}

namespace RampChart
variable (h : RampChart R δ ε V W K t (a t) (b t) (g t))
include h

theorem gamma_bound (x : ℝ) : ‖cutGamma R a b g (t,x)‖ ≤ stripError R δ ε := by
  have hR := h.radius
  have hd := h.width
  have he := h.error
  simp only [cutGamma]
  split_ifs with hx
  swap
  · rw [norm_zero]
    unfold stripError
    positivity
  have hb : closedBall (x : ℂ) δ ⊆ V :=
    (closedBall_subset_closedBall (by linarith : δ ≤ 3 * δ)).trans
      (h.inner x (abs_le.mp hx))
  have hag : ‖((a t) : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨h.left, h.order.le.trans h.right⟩
  have hbg : ‖((b t) : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨h.left.trans h.order.le, h.right⟩
  have hzg : ‖(x : ℂ)‖ ≤ R := by simpa using hx
  let L := 2 * R
  have hm : ‖(x : ℂ) - (((a t) : ℂ) + (b t)) / 2‖ ≤ L := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
    unfold L
    linarith [norm_add_le ((a t) : ℂ) ((b t) : ℂ)]
  have hl : ‖((((b t) : ℂ) - (a t)) / 2) ^ 2 / (π : ℂ)‖ ≤ R ^ 2 / π := by
    rw [norm_div, norm_pow, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    exact pow_le_pow_left₀ (by positivity) (by linarith [norm_sub_le ((b t) : ℂ) ((a t) : ℂ)]) 2
  have H := interiorF_bound h.convex h.opened (h.mem_segment (left_mem_Icc.mpr h.order.le))
    (h.mem_segment (right_mem_Icc.mpr h.order.le)) h.analytic h.close hd h.outer hb
  exact H.trans (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hm) he)
      (mul_le_mul_of_nonneg_right hl (by positivity))) hd.le)


theorem line_minorant (hsmall : stripError R δ ε ≤ 1/2)
    (ha : -r ≤ a t) (hb : b t ≤ r) (x : ℝ) :
    (cutGamma R a b g (t,x)).re + (1/2) * (tailMask r (t,x)).re ≤
      (lineResponse K t (a t) (b t) (g t) x).re := by
  by_cases hx : x ∈ Ioo (a t) (b t)
  · have hi : |x| ≤ R := abs_le.mpr ⟨h.left.trans hx.1.le, hx.2.le.trans h.right⟩
    have hj : |x| ≤ r := abs_le.mpr ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
    simp [cutGamma,hi,tailMask,not_lt.mpr hj,lineResponse,hx]
  · have h₁ := (Complex.re_le_norm _).trans ((h.gamma_bound x).trans hsmall)
    have h₂ : (tailMask r (t,x)).re ≤ 1 := by unfold tailMask; split <;> simp
    rw [lineResponse, ite_eq_right hx, Complex.ofReal_re]
    linarith [exteriorBeta_ge_one K t x]

#print axioms gamma_bound
#print axioms line_minorant
end RampChart

theorem gamma_measurable
    (hf : ContinuousOn (fun p : ℝ × ℝ => interiorF (g p.1) (a p.1) (b p.1) p.2)
      {p | |p.2| ≤ R}) : Measurable (cutGamma R a b g) := by
  classical
  have hs : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ R} :=
    measurableSet_le (show Measurable (fun p : ℝ × ℝ => |p.2|) from continuous_snd.abs.measurable) measurable_const
  exact hf.measurable_piecewise (continuousOn_const (c := (0 : ℂ))) hs

theorem tail_measurable (r : ℝ) : Measurable (tailMask r) := by
  unfold tailMask
  exact Measurable.ite (measurableSet_lt measurable_const (show Measurable (fun p : ℝ × ℝ => |p.2|) from continuous_snd.abs.measurable))
    measurable_const measurable_const

end Wigner.Strip.Interior
