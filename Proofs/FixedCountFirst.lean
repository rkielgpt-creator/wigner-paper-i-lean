module
public import FixedCountBox

@[expose] public section

/-! # First-derivative oscillatory estimate with a monotone derivative -/
noncomputable section
namespace Flandrin.FixedCount.Oscillation
open MeasureTheory Set Complex

def wave (f : ℝ → ℝ) (x : ℝ) : ℂ := exp (↑(f x)*I)

theorem wave_norm (f : ℝ → ℝ) (x : ℝ) : ‖wave f x‖ = 1 := norm_exp_ofReal_mul_I _

theorem wave_continuous {f : ℝ → ℝ} (hf : Continuous f) : Continuous (wave f) := by
  unfold wave
  fun_prop

theorem abs_integral {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hc : ContinuousOn w (Icc a b)) (hw : ∀ x ∈ Icc a b, w x ≠ 0) :
    (∫ x in a..b, |w x|) = |∫ x in a..b, w x| := by
  have he : (∀ x ∈ Icc a b, 0 ≤ w x) ∨ (∀ x ∈ Icc a b, w x ≤ 0) := by
    by_contra! h
    obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := h
    obtain ⟨z,hz,hz'⟩ := isPreconnected_Icc.intermediate_value₂ hx hy hc
      (continuousOn_const (c := (0:ℝ))) hx'.le hy'.le
    exact hw z hz hz'
  rcases he with h|h
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab h)]
    exact intervalIntegral.integral_congr (fun x hx => abs_of_nonneg
      (h _ (by rwa [uIcc_of_le hab] at hx)))
  · have hn : (∫ x in a..b, w x) ≤ 0 := by
      have h₀ := intervalIntegral.integral_nonneg (μ := volume) (f := fun x => -w x)
        hab (fun x hx => neg_nonneg.mpr (h x hx))
      rwa [intervalIntegral.integral_neg,neg_nonneg] at h₀
    rw [abs_of_nonpos hn, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun x hx => abs_of_nonpos
      (h _ (by rwa [uIcc_of_le hab] at hx)))

theorem first_bound {a b L : ℝ} (hab : a ≤ b) (hL : 0 < L)
    {f g d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (d x) x) (hd : Continuous d)
    (h₁ : ∀ x ∈ Icc a b, L ≤ |g x|) (h₂ : ∀ x ∈ Icc a b, d x ≠ 0) :
    ‖∫ x in a..b, wave f x‖ ≤ 4/L := by
  let r := fun x => (g x)⁻¹
  let r' := fun x => -d x/(g x)^2
  have hn (x : ℝ) (hx : x ∈ Icc a b) : g x ≠ 0 := abs_pos.mp (hL.trans_le (h₁ x hx))
  have hb (x : ℝ) (hx : x ∈ Icc a b) : |r x| ≤ 1/L := by
    rw [show r x = _ from rfl,abs_inv,one_div]
    simpa only [one_div] using one_div_le_one_div_of_le hL (h₁ x hx)
  have hr (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt r (r' x) x := (hg x).inv (hn _ hx)
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hc' : ContinuousOn r' (Icc a b) :=
    hd.neg.continuousOn.div₀ (hc.pow 2).continuousOn (fun x hx => pow_ne_zero _ (hn x hx))
  have hi : IntervalIntegrable r' volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])
  have ht : (∫ x in a..b, |r' x|) ≤ 2/L := by
    rw [abs_integral hab hc' (fun x hx =>
        div_ne_zero (neg_ne_zero.mpr (h₂ x hx)) (pow_ne_zero _ (hn x hx))),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := r) (fun x hx => hr _ (by rwa [uIcc_of_le hab] at hx)) hi]
    rw [show 2/L = 1/L+1/L by ring]
    exact (abs_sub _ _).trans (add_le_add (hb b (right_mem_Icc.mpr hab))
      (hb a (left_mem_Icc.mpr hab)))
  have hw : Continuous (wave f) := wave_continuous
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt)
  let F := fun x => wave f x * (r x:ℂ)
  let G := fun x => wave f x * (r' x:ℂ)
  have hG : IntervalIntegrable G volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hw.continuousOn.mul (continuous_ofReal.comp_continuousOn hc')
  have hF (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt F (wave f x * I + G x) x := by
    rw [uIcc_of_le hab] at hx
    have hd₀ := (((hf x).ofReal_comp.mul_const I).cexp).mul (hr x hx).ofReal_comp
    have hx₀ : (g x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (hn x hx)
    convert hd₀ using 1
    · rfl
    unfold G wave r
    rw [ofReal_inv]
    field_simp
  have hI : IntervalIntegrable (fun x => wave f x * I) volume a b :=
    (hw.mul continuous_const).intervalIntegrable a b
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hI.add hG)
  change (∫ x in a..b, wave f x * I + G x) = F b - F a at he
  rw [intervalIntegral.integral_add hI hG,intervalIntegral.integral_mul_const] at he
  have he' : ‖∫ x in a..b, G x‖ ≤ 2/L := by
    apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
    simpa only [G,norm_mul,wave_norm,one_mul,norm_real,Real.norm_eq_abs] using ht
  have hF' (x : ℝ) (hx : x ∈ Icc a b) : ‖F x‖ ≤ 1/L := by
    simpa only [F,norm_mul,wave_norm,one_mul,norm_real,Real.norm_eq_abs] using hb x hx
  have hμ := norm_sub_le (F b - F a) (∫ x in a..b, G x)
  rw [← he,add_sub_cancel_right,norm_mul,norm_I,mul_one,he] at hμ
  refine hμ.trans ?_
  rw [show 4/L = 1/L+1/L+2/L by ring]
  exact add_le_add ((norm_sub_le _ _).trans (add_le_add (hF' b (right_mem_Icc.mpr hab))
    (hF' a (left_mem_Icc.mpr hab)))) he'

#print axioms first_bound
end Flandrin.FixedCount.Oscillation
