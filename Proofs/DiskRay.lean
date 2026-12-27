module
public import ChartAssembly

@[expose] public section

/-! Propagate an open zero set of the physical correction along each real radius. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Metric Wigner.Fock
open scoped ComplexConjugate Interval

theorem projection_bound (t : ℝ) (z : ℂ) : |lineProjection t z| ≤ ‖z‖ := by
  have he : lineProjection t z = (conj (circleMap 0 1 t) * z).re := by
    simp [lineProjection, circleMap_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [he]
  exact (Complex.abs_re_le_norm _).trans (by simp)

variable {V : Set ℂ} {R δ : ℝ}

theorem analytic_ray {F : ℝ → ℂ → ℂ}
    (hf : ContinuousOn (Function.uncurry F) (univ ×ˢ V))
    (ha : ∀ t : ℝ, AnalyticOnNhd ℂ (F t) V)
    (hd : 0 < δ) (hx : ∀ x : ℝ, |x| ≤ R → closedBall (x : ℂ) δ ⊆ V)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    AnalyticOnNhd ℝ (fun s : ℝ => ∫ t in (-π)..π, F t (s * (lineProjection t z : ℂ)))
      (Icc 0 1) := by
  intro s hs
  let D := ball (s : ℂ) (δ / (‖z‖ + 1))
  have hm {w : ℂ} (hw : w ∈ D) (t : ℝ) : w * ↑(lineProjection t z) ∈ V := by
    have ht := projection_bound t z
    have h0 : |s * lineProjection t z| ≤ R := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (ht.trans hz)
    apply hx _ h0
    rw [mem_closedBall, Complex.ofReal_mul, dist_eq_norm, ← sub_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (ht.trans (by linarith : ‖z‖ ≤ ‖z‖ + 1))
      dist_nonneg).trans ((lt_div_iff₀ (by positivity)).mp (mem_ball.mp hw)).le
  let f (p : ℂ × ℂ) (t : ℝ) := F t (p.1 * ↑(lineProjection t z))
  have hn : AnalyticOnNhd ℂ (fun p => ∫ t in (-π)..π, f p t) (D ×ˢ univ) := by
    apply joint_interval isOpen_ball isOpen_univ
    · apply hf.comp (f := fun p : (ℂ × ℂ) × ℝ => (p.2,p.1.1 * ↑(lineProjection p.2 z)))
      · unfold lineProjection
        fun_prop
      exact fun p hp => ⟨mem_univ _, hm hp.1.1 _⟩
    · intro t _ p hp
      exact (ha t _ (hm hp.1 t)).comp (f := fun p : ℂ × ℂ => p.1 * ↑(lineProjection t z))
        (by exact (analyticAt_fst (p := p)).fun_mul (show AnalyticAt ℂ (fun _ : ℂ × ℂ =>
          (lineProjection t z : ℂ)) p from analyticAt_const))
  have hsD : (s : ℂ) ∈ D := mem_ball_self (by positivity)
  have h := (hn.curry_left (y := (0:ℂ))) (s : ℂ) ⟨hsD, mem_univ _⟩
  exact (h.restrictScalars (𝕜 := ℝ)).comp (f := Complex.ofRealCLM) (Complex.ofRealCLM.analyticAt s)

#print axioms analytic_ray
end Wigner.Strip.Interior
