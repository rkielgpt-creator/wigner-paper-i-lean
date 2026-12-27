module
public import AngularDecayAverage

@[expose] public section

/-!
The actual cutoff symbol of bp:angular. A continuation is only needed
for positions in the fixed closed interval. Real periodicity can also be
deduced from the physical Abel limits on overlapping open projections.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock

variable {R σ M δ ε : ℝ} {a b : ℝ → ℝ} {g : ℝ → ℂ → ℂ}

/-- Decay for the cutoff average in the manuscript. Each complex angular
slice agrees with the physical interior response at real angles. -/
theorem angularCoeff_cutGamma_bound (hσ : 0 ≤ σ) (hM : 0 ≤ M)
    (hp : ∀ x, Function.Periodic (fun t => cutGamma R a b g (t, x)) (2 * π))
    (hf : ContinuousOn (fun p : ℝ × ℝ => interiorF (g p.1) (a p.1) (b p.1) p.2)
      {p | |p.2| ≤ R})
    (he : ∀ x : ℝ, |x| ≤ R → ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (angleBand σ) ∧
      (∀ t : ℝ, f t = interiorF (g t) (a t) (b t) x) ∧ ∀ z ∈ angleBand σ, ‖f z‖ ≤ M)
    (ρ : ℝ) (j : ℤ) :
    ‖angularCoeff (ridgeAverage (cutGamma R a b g)) ρ j‖ ≤ M * exp (-σ * |(j : ℝ)|) := by
  refine angularCoeff_ridgeAverage_bound hσ (gamma_measurable hf) hp ?_ ρ j
  intro x
  by_cases hx : |x| ≤ R
  · obtain ⟨f, ha, ht, hb⟩ := he x hx
    exact ⟨f, ha, fun t => by simp only [cutGamma, ite_eq_left hx, ht], hb⟩
  · exact ⟨fun _ => 0, analyticOnNhd_const, fun t => by simp [cutGamma, hx],
      fun _ _ => by simpa using hM⟩

variable {K V W : Set ℂ} {t u v : ℝ} {k : ℂ → ℂ}

private theorem analytic_trace (h : RampChart R δ ε V W K t u v k) :
    AnalyticOnNhd ℝ (fun x : ℝ => interiorF k u v x) (Icc (-R) R) := by
  have hh := halfHilbert_slice h.convex h.opened
    (h.mem_segment (left_mem_Icc.mpr h.order.le))
    (h.mem_segment (right_mem_Icc.mpr h.order.le)) (h.analytic.mono h.sub)
  have hf : AnalyticOnNhd ℂ (interiorF k u v) V :=
    fun z hz => analyticAt_const.fun_sub (hh.deriv z hz)
  intro x hx
  have hd := h.width
  have hz : (x : ℂ) ∈ V := h.inner x hx (Metric.mem_closedBall_self (by positivity))
  exact ((hf _ hz).restrictScalars (𝕜 := ℝ)).comp
    (f := Complex.ofRealCLM) (Complex.ofRealCLM.analyticAt x)

private theorem trace_limit (h : RampChart R δ ε V W K t u v k) {x : ℝ} (hx : x ∈ Ioo u v) :
    Tendsto (fun s => 1 - (2 : ℂ)⁻¹ * chordRamp s K t x)
      (𝓝[>] 0) (𝓝 (interiorF k u v x)) :=
  interior_chordRamp_limit h.convex h.opened (h.analytic.mono h.sub)
    (h.mem_segment (left_mem_Icc.mpr h.order.le))
    (h.mem_segment (right_mem_Icc.mpr h.order.le)) h.real h.chord hx

/-- The actual continued multiplier is periodic even if separately
chosen spatial charts and factorizations were used at angles a period apart. -/
theorem cutGamma_periodic
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (a t) (b t) (g t))
    (ho : ∀ t, 0 ∈ Ioo (a t) (b t)) (x : ℝ) :
    Function.Periodic (fun t => cutGamma R a b g (t, x)) (2 * π) := by
  intro t
  by_cases hx : |x| ≤ R
  swap
  · simp [cutGamma, hx]
  simp only [cutGamma, ite_eq_left hx]
  obtain ⟨_, _, h₁⟩ := hc (t + 2 * π)
  obtain ⟨_, _, h₂⟩ := hc t
  have hz : (0 : ℝ) ∈ Icc (-R) R := ⟨neg_nonpos.mpr h₂.radius.le, h₂.radius.le⟩
  refine (analytic_trace h₁).eqOn_of_preconnected_of_eventuallyEq (analytic_trace h₂)
    (convex_Icc _ _).isPreconnected hz ?_ (abs_le.mp hx)
  filter_upwards [isOpen_Ioo.mem_nhds (ho (t + 2 * π)), isOpen_Ioo.mem_nhds (ho t)]
    with y hy₁ hy₂
  have he (s : ℝ) : chordRamp s K (t + 2 * π) y = chordRamp s K t y := by
    simp only [chordRamp, chordSlice, radonSlice, ray, periodic_circleMap 0 1 t]
  have h := trace_limit h₁ hy₁
  simp_rw [he] at h
  exact tendsto_nhds_unique h (trace_limit h₂ hy₂)

#print axioms angularCoeff_cutGamma_bound
#print axioms cutGamma_periodic

end Wigner.Strip.Interior
