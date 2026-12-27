module
public import DiskRay

@[expose] public section

/-! The identity principle only needs a germ at zero, even for the closed disk. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Metric Wigner.Fock

theorem disk_continuation {U V : Set ℂ} {G : ℂ → ℂ → ℂ} {A B : ℂ → ℂ}
    {a b : ℝ → ℝ} {R δ : ℝ} (hR : 0 < R) (hd : 0 < δ)
    (hU : IsOpen U) (hreal : ∀ t : ℝ, (t : ℂ) ∈ U) (ho : IsOpen V) (hV : Convex ℝ V)
    (hx : ∀ x : ℝ, |x| ≤ R → closedBall (x : ℂ) δ ⊆ V)
    (hg : AnalyticOnNhd ℂ (Function.uncurry G) (U ×ˢ V))
    (ha : AnalyticOnNhd ℂ A U) (hb : AnalyticOnNhd ℂ B U)
    (ma : MapsTo A U V) (mb : MapsTo B U V)
    (ht : ∀ t : ℝ, A t = ↑(a t) ∧ B t = ↑(b t))
    (hz : ∀ᶠ z : ℂ in 𝓝 0, ridgeAverage (cutGamma R a b (fun t => G t)) z = 0)
    (z : ℂ) (hzR : ‖z‖ ≤ R) :
    ridgeAverage (cutGamma R a b (fun t => G t)) z = 0 := by
  let F (t : ℝ) := interiorF (G t) (A t) (B t)
  have hj := interiorF_joint hU ho hV hg ha hb ma mb
  have hc : ContinuousOn (Function.uncurry F) (univ ×ˢ V) :=
    hj.continuousOn.comp (f := fun p : ℝ × ℂ => ((p.1 : ℂ), p.2))
      (by fun_prop) (fun p hp => ⟨hreal _,hp.2⟩)
  have hfa (t : ℝ) : AnalyticOnNhd ℂ (F t) V :=
    (hj.curry_right (x := (t : ℂ))).mono (fun _ hv => ⟨hreal _,hv⟩)
  let I (s : ℝ) := (2 * (π : ℂ))⁻¹ *
    ∫ t in (-π)..π, F t (s * (lineProjection t z : ℂ))
  have hi : AnalyticOnNhd ℝ I (Icc 0 1) := fun s hs =>
    analyticAt_const.fun_mul (analytic_ray hc hfa hd hx hzR s hs)
  have he (s : ℝ) (hs : ‖s • z‖ ≤ R) :
      ridgeAverage (cutGamma R a b (fun t => G t)) (s • z) = I s := by
    unfold I
    rw [ridgeAverage, intervalIntegral.integral_of_le
      (by linarith [pi_pos] : -π ≤ π), integral_Ioc_eq_integral_Ioo]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    have hl : lineProjection t (s • z) = s * lineProjection t z := by
      simp only [lineProjection, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      ring
    simp only [cutGamma, F, (ht t).1, (ht t).2, hl, Complex.ofReal_mul]
    exact ite_eq_left (by rw [← hl]; exact (projection_bound t _).trans hs)
  have ht0 : Tendsto (fun s : ℝ => s • z) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun s : ℝ => s • z) by fun_prop).tendsto 0
  have heq : I =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht0.eventually hz, ht0.eventually (ball_mem_nhds _ hR)] with s hs hb'
    have h : ‖s • z‖ < R := by simpa using hb'
    exact (he s h.le).symm.trans hs
  have h1 := hi.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_Icc _ _).isPreconnected (left_mem_Icc.mpr zero_le_one) heq
    (right_mem_Icc.mpr zero_le_one)
  simpa only [one_smul] using (he 1 (by simpa using hzR)).trans h1

#print axioms disk_continuation
end Wigner.Strip.Interior
