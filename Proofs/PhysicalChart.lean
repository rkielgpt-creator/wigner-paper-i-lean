module
public import AngularDecayChart
public import StripOperator

@[expose] public section

/-! The real trace of the analytic chord factor and a smallness threshold. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Metric Wigner.Fock

theorem chord_factor_real {K : Set ℂ} (hk : MeasurableSet K)
    {a b t : ℝ} {g : ℂ → ℂ}
    (hg : ContinuousOn (fun x : ℝ => g x) (Ioo a b))
    (hc : chordSlice K t =ᵐ[volume] (Ioc a b).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u)) :
    ∀ y ∈ Ioo a b, (g y).im = 0 := by
  have he : (fun y : ℝ => (g y).im) =ᵐ[volume.restrict (Ioo a b)] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem measurableSet_Ioo] with y hy hm
    rw [chordSlice_eq_length hk, indicator_of_mem (Ioo_subset_Ioc_self hm)] at hy
    have hp := congrArg Complex.im hy
    have hpos := Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hm.1) (sub_pos.mpr hm.2))
    norm_num [Complex.mul_im, Complex.mul_re] at hp
    exact hp.resolve_left hpos.ne'
  exact fun y hy => Measure.eqOn_Ioo_of_ae_eq volume he
    (Complex.continuous_im.comp_continuousOn hg) continuousOn_const hy

theorem strip_threshold {R δ C L : ℝ} (hr : 0 < R) (hd : 0 < δ)
    (hc : 0 < C) (hl : 0 < L) :
    ∃ e : ℝ, 0 < e ∧ ∀ ε : ℝ, 0 ≤ ε → ε < e →
      L * ε < 1 ∧ stripError R δ (C * ε) ≤ 1/2 ∧
      stripError R δ (C * ε) = stripError R δ C * ε := by
  have hp : 0 < stripError R δ C := by unfold stripError; positivity
  refine ⟨min (1/L) ((1/2)/stripError R δ C), by positivity, ?_⟩
  intro ε _ he
  rw [lt_min_iff, lt_div_iff₀ hl, lt_div_iff₀ hp] at he
  have heq : stripError R δ (C * ε) = stripError R δ C * ε := by unfold stripError; ring
  exact ⟨by linarith [he.1], by rw [heq, mul_comm]; exact he.2.le, heq⟩

#print axioms chord_factor_real
#print axioms strip_threshold
end Wigner.Strip.Interior
