module
public import WignerRateIntegratedUpper
public import StripProfileResidual

@[expose] public section

/-!
Section 8, sharpness at the critical width. Every residual upper bound
for the normalized lower rate is at least the uniform disk exponent.
No assumption on the choice of scales is needed for this direction.
-/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology Wigner.Fock

theorem residual_bound_ge_gamma {s : ℝ} (symm boundary : Prop) (hs : 0 < s)
    (hc : s ≤ critical) (D : Set ℝ) {b : ℝ}
    (hres : {P : StripProfile s symm boundary | P.lowerRate hs D ≤ (b:EReal)}
      ∈ residual (StripProfile s symm boundary)) :
    Rate.gamma s ≤ b := by
  have hpos : 0 < Rate.gamma s := by
    rcases hc.eq_or_lt with rfl | hs'
    · rw [Rate.gamma_critical]
      exact zero_lt_one
    · exact (Rate.gamma_bound hs hs').1
  by_contra! h
  obtain ⟨g,hg,hg'⟩ := exists_between (max_lt hpos h)
  obtain ⟨hg0,hbg⟩ := max_lt_iff.mp hg
  obtain ⟨ε,C,hε,hC,hu⟩ := uniform_rate_upper symm boundary hs hc hg0 hg'
  apply hbg.not_ge
  apply residual_bound_ge_uniform symm boundary hs D hres
  filter_upwards [Metric.ball_mem_nhds (unitProfile s symm boundary) hε] with P hP
  have hd : dist P diskProfile < ε := Metric.mem_ball.mp hP
  exact ⟨C,hC,(eventually_ge_atTop (1:ℝ)).mono fun R hR => hu P hd R hR⟩

theorem residual_critical_bound (symm boundary : Prop) (D : Set ℝ) {b : ℝ}
    (hres : {P : StripProfile critical symm boundary | P.lowerRate Rate.crit_pos D ≤ (b:EReal)}
      ∈ residual (StripProfile critical symm boundary)) :
    1 ≤ b := by
  simpa only [Rate.gamma_critical] using
    residual_bound_ge_gamma symm boundary Rate.crit_pos le_rfl D hres

#print axioms residual_bound_ge_gamma
#print axioms residual_critical_bound
end Wigner.Oval.StripProfile
