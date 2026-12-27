module
public import OpposingLowCriticalPhase

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
attribute [local instance] Measure.Subtype.measureSpace
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {f : ι → Params} {H : ι → Amp}


theorem Bound.const {F : ℝ → ℝ → ℂ} {C : ℝ} (h : Bound a b F C) (k : ℂ) :
    Bound a b (fun t w => k * F t w) (‖k‖ * C) := by
  intro u
  have he : applyKernel (fun t w => k * F t w) u = fun t => k * applyKernel F u t := by
    funext t
    simp only [applyKernel,mul_assoc,integral_const_mul]
  rw [he]
  refine ⟨(h u).1.const_mul k,?_⟩
  have hn : ltwo (fun t => k * applyKernel F u t) = ‖k‖ * ltwo (applyKernel F u) := by
    unfold ltwo
    simp only [norm_mul,mul_pow,integral_const_mul]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rw [hn,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h u).2 (norm_nonneg _)

def criticalKernel (β : ℝ) (s : Params) (H : Amp) (U W : ℝ) :=
  ((↑(√(s.lambda*s.eta^2)) : ℂ)⁻¹) *
    ((↑(s.lambda*s.rho):ℂ) * ∫ z in (1/2:ℝ)..2, H z W U *
      wave (phaseCriticalValue β (s.q*z) s.R (s.R*U) (s.R*(s.q^2*s.rho^2*W)) s.theta))

theorem CriticalChart.kernel_eq {L : ℝ} {s : Params} {F : Amp}
    (h : CriticalChart β a b c d r δ) (hs : Shell δ L s) (hv : s.scales ∈ disk δ)
    (hf : Stationary.interior a b c d (1/2) 2 (entry F)) :
    criticalKernel β s F = fun t w => ((↑(√(s.lambda*s.eta^2)):ℂ)⁻¹) *
      original (1/2) 2 s.lambda s.rho (s.crit β) F t w := by
  funext t w
  unfold criticalKernel original
  congr 1
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hz
  by_cases hh : F z w t = 0
  · simp only [hh,zero_mul]
  · have hm := hf.subset (subset_tsupport _ (show
        (w,z,t) ∈ Function.support (Function.uncurry (entry F)) from hh))
    have hx : (w,z,t) ∈ basicBox a b c d := ⟨Ioo_subset_Icc_self hm.1,hz,hm.2.2⟩
    simp only [h.actual hv (zero_lt_one.trans_le hs.R) hs.q hs.rho hx]

theorem Shell.critical_factor {s : Params} {L : ℝ} (h : Shell δ L s) (B : ℝ) :
    ‖((↑(√(s.lambda*s.eta^2)) : ℂ)⁻¹)‖ * (B * (√s.lambda * s.rho)) =
      B * (s.rho/s.eta) := by
  have hL : 0 < s.lambda := mul_pos (zero_lt_one.trans_le h.R) h.q
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    Real.sqrt_mul hL.le,sqrt_sq h.eta.le]
  have hp := h.eta
  field_simp

/-- At the exact critical value in the t variable, the prefactor
(λη²)⁻¹ᐟ² changes the perturbation bound into ρ/η. -/
theorem critical_estimate (hp : Panel a b c d r) (hb : 0 < β) :
    ∃ δ, 0 < δ ∧ ∀ (ι : Type) (L : ℝ) (f : ι → Params) (H : ι → Amp),
      (∀ i, Shell δ L (f i)) → (∀ i, (f i).rho ≤ δ) → Cutoffs a b c d H →
      ∃ C, 1 ≤ C ∧ ∀ i, Bound a b (criticalKernel β (f i) (H i)) (C*((f i).rho/(f i).eta)) := by
  obtain ⟨δ,hδ,hm⟩ := hp.near hb
  let d₀ := min δ 1
  have h' : CriticalChart β a b c d r d₀ :=
    ⟨hp,hb,(Set.prod_mono (Metric.closedBall_subset_closedBall (min_le_left _ _))
      Subset.rfl).trans hm⟩
  refine ⟨d₀,lt_min hδ one_pos,?_⟩
  intro ι L f H hs hr hc
  have hv (i : ι) : (f i).scales ∈ disk d₀ :=
    disk_mem (hs i).q.le (hs i).upper (by rw [abs_of_pos (hs i).rho]; exact hr i)
  obtain ⟨B,hB⟩ := hc.amplitude
  obtain ⟨K,hK⟩ := Local.perturbation hp.input hp.output (by norm_num) hp.margin
    (h'.control hv) (fun i => h'.perturb (hv i)) B
  refine ⟨max 1 K,le_max_left _ _,fun i => ?_⟩
  have hL := ((hs i).valid (min_le_right _ _)).lambda
  have hk : Bound a b (original (1/2) 2 (f i).lambda (f i).rho ((f i).crit β) (H i))
      (K*(√(f i).lambda*(f i).rho)) := hK i 1 _ _ _
    ((hB i).packet hp.input hp.output (by norm_num) le_rfl (by rwa [one_pow])
      (hs i).rho (hs i).rho_le)
  rw [h'.kernel_eq (hs i) (hv i) (hc.support i)]
  refine (hk.const _).mono ?_
  rw [(hs i).critical_factor K]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (div_pos (hs i).rho (hs i).eta).le

#print axioms critical_estimate

end Flandrin.OpposingTemporal.Stationary.Low
