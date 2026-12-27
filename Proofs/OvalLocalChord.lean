module
public import OvalMorse
public import OvalOddChord

@[expose] public section

/-! Analytic chord factor of an endpoint germ. The input transverse
coordinate is in the original parameter, before taking a square root. -/

noncomputable section
namespace Wigner.Oval
open Real Set Filter Metric Topology

variable {t : ℂ} {D Y U : ℂ → ℂ → ℂ} {W : ℂ → ℂ} {κ b w : ℝ}

private theorem local_odd (hY : AnalyticAt ℂ (Function.uncurry Y) (t,0)) :
    ∃ H : ℂ → ℂ → ℂ, AnalyticAt ℂ (Function.uncurry H) (t,0) ∧ H t 0 = deriv (Y t) 0 ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (t,0), Y p.1 p.2 - Y p.1 (-p.2) = 2*p.2 * H p.1 (p.2^2) := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hY.eventually_analyticAt
  rw [← closedBall_prod_same] at h
  have hA : AnalyticOnNhd ℂ (Function.uncurry Y) (ball t r ×ˢ closedBall 0 r) :=
    fun _ hp => h ⟨ball_subset_closedBall hp.1,hp.2⟩
  refine ⟨oddChord r Y, oddChord_joint hr isOpen_ball hA _
    ⟨mem_ball_self hr,mem_ball_self (pow_pos hr _)⟩,
    oddChord_zero hr isOpen_ball hA (mem_ball_self hr), ?_⟩
  have hm : ball t r ×ˢ ball (0:ℂ) r ∈ 𝓝 (t,0) := by
    rw [ball_prod_same]
    exact ball_mem_nhds _ hr
  filter_upwards [hm] with p hp
  have hf : AnalyticOnNhd ℂ (Y p.1) (closedBall 0 r) :=
    fun u hu => (hA (p.1,u) ⟨hp.1,hu⟩).curry_right
  exact (oddChord_mul hf hp.2).symm

private theorem transverse_speed (hb : 0 < b) (hk : 0 < κ) :
    (b:ℂ) * (localRoot (((κ * b^2:ℝ):ℂ) / 2))⁻¹ = ((√(2/κ) : ℝ) : ℂ) := by
  have hp : 0 < κ*b^2/2 := by positivity
  rw [show ((κ * b^2:ℝ):ℂ) / 2 = ((κ * b^2/2:ℝ):ℂ) by push_cast; rfl,
    localRoot_real hp.le, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_inj]
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  rw [mul_pow, inv_pow, Real.sq_sqrt hp.le]
  field_simp

/-- Local chord data at depth zero. The identities are for the two
nearby parameter branches. Identifying the full convex slice is separate. -/
structure LocalChord (D Y U G : ℂ → ℂ → ℂ) (W : ℂ → ℂ) (t : ℂ) (κ w : ℝ) : Prop where
  inverse : DepthInverse D U t
  joint : AnalyticAt ℂ (Function.uncurry G) (t,0)
  speed : deriv (fun v => Y t (U t v)) 0 = ((√(2/κ) : ℝ) : ℂ)
  endpoint : G t 0 = ((√(2/(κ*w)) : ℝ) : ℂ)
  chord : ∀ᶠ p : ℂ × ℂ in 𝓝 (t,0),
    Y p.1 (U p.1 p.2) - Y p.1 (U p.1 (-p.2)) =
    2 * p.2 * localRoot (W p.1 - p.2^2) * G p.1 (p.2^2)

/-- Construct the chord germ and compute its endpoint value from inward
normal acceleration and positive transverse velocity. -/
theorem exists_localChord (hD : AnalyticAt ℂ (Function.uncurry D) (t,0))
    (hz : ∀ᶠ s in 𝓝 t, D s 0 = 0 ∧ deriv (D s) 0 = 0)
    (hY : AnalyticAt ℂ (Function.uncurry Y) (t,0)) (hW : AnalyticAt ℂ W t)
    (hk : 0 < κ) (hb : 0 < b) (hw : 0 < w)
    (hacc : deriv (deriv (D t)) 0 = ((κ*b^2 : ℝ) : ℂ))
    (hvel : deriv (Y t) 0 = b) (hwidth : W t = w) :
    ∃ U G, LocalChord D Y U G W t κ w := by
  obtain ⟨U,hU⟩ := exists_depthInverse hD hz (by positivity : 0 < κ*b^2) hacc
  let F (s v : ℂ) := Y s (U s v)
  have hf : AnalyticAt ℂ (Function.uncurry F) (t,0) := by
    have hy : AnalyticAt ℂ (Function.uncurry Y) (t,U t 0) := by rw [hU.zero]; exact hY
    exact hy.fun_comp (f := fun p : ℂ × ℂ => (p.1,U p.1 p.2)) (analyticAt_fst.prod hU.joint)
  have hs : deriv (F t) 0 = ((√(2/κ) : ℝ) : ℂ) := by
    have hy : AnalyticAt ℂ (Y t) (U t 0) := by rw [hU.zero]; exact hY.curry_right
    have hu : AnalyticAt ℂ (U t) 0 := hU.joint.curry_right
    change deriv (Y t ∘ U t) 0 = _
    rw [(hy.differentiableAt.hasDerivAt.comp 0 hu.differentiableAt.hasDerivAt).deriv,
      hU.zero, hvel, hU.slope, hacc]
    exact transverse_speed hb hk
  obtain ⟨H,hH,h0,he⟩ := local_odd hf
  let L (p : ℂ × ℂ) := localRoot (W p.1 - p.2)
  have hL : AnalyticAt ℂ L (t,0) :=
    localRoot_joint ((hW.fun_comp analyticAt_fst).fun_sub analyticAt_snd)
      (by simp [hwidth]) hw
  have hL0 : L (t,0) = ((√w : ℝ) : ℂ) := by
    simp only [L, hwidth, sub_zero, localRoot_real hw.le]
  have hn : L (t,0) ≠ 0 := hL0 ▸ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hw).ne'
  refine ⟨U,fun s z => H s z / L (s,z), hU, hH.fun_div hL hn, hs, ?_, ?_⟩
  · rw [h0,hs,hL0,← Complex.ofReal_div,← Real.sqrt_div (by positivity), div_div]
  · have ht : Tendsto (fun p : ℂ × ℂ => (p.1,p.2^2)) (𝓝 (t,0)) (𝓝 (t,0)) := by
      have hc : ContinuousAt (fun p : ℂ × ℂ => (p.1,p.2^2)) (t,0) := by fun_prop
      simpa using hc.tendsto
    filter_upwards [he,ht.eventually (hL.continuousAt.eventually_ne hn)] with p hp hn'
    change F p.1 p.2 - F p.1 (-p.2) =
      2 * p.2 * L (p.1,p.2^2) * (H p.1 (p.2^2) / L (p.1,p.2^2))
    rw [hp, mul_assoc (2*p.2), mul_div_cancel₀ _ hn']

#print axioms exists_localChord
end Wigner.Oval
