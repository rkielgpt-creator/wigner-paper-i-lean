module
public import OpposingTemporalOriginal

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. Conditional reduction for the original
temporal kernel. The shared assumptions specify the actual saddle
chart, its scaled amplitude and nonstationary annular estimates at
bounded frequencies. The second bound also needs the mixed derivative
estimates of the critical value. Neither operator bound is an input.
-/
noncomputable section
namespace Flandrin.OpposingTemporal
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped Interval
attribute [local instance] Measure.Subtype.measureSpace

/-- Data for a normalized saddle expansion on the bounded frequency chart.
Here t denotes the output energy and w the input energy. -/
structure ChartData (a b c d z₀ z₁ l r M N R D C L p ρ : ℝ)
    (Θ : ℝ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ → ℂ) (J : ℝ → ℝ → ℂ) : Prop where
  input : a ≤ b
  output : c ≤ d
  time : z₀ ≤ z₁
  transverse : l ≤ r
  chartAmp : 0 ≤ M
  annuli : 0 ≤ N
  frequency : 1 ≤ R
  phase : 0 ≤ D
  amp : 0 ≤ C
  scale : 1 ≤ p
  large : p^3 ≤ L
  energyPos : 0 < ρ
  energyLe : ρ ≤ 1
  continuousPhase : Continuous (fun q : ℝ × ℝ × ℝ => Θ q.1 q.2.1 q.2.2)
  continuousAmp : Continuous (fun q : ℝ × ℝ × ℝ => H q.1 q.2.1 q.2.2)
  supported : ∀ t ∉ Icc c d, ∀ w ∈ Icc a b, ∀ z ∈ [[z₀,z₁]], H z w t = 0
  tail : ∀ w ∈ Icc a b, ∀ z ∈ [[z₀,z₁]], tailPhase c d R D (Θ z w)
  derivatives : ∀ w ∈ Icc a b, ∀ z ∈ [[z₀,z₁]], amplitude c d C p (H z w)
  continuousMain : Continuous (Function.uncurry J)
  mainSupport : ∀ x, R < |x| → ∀ w ∈ Icc a b, J x w = 0
  localForm : ∀ x, |x| ≤ R → ∀ w ∈ Icc a b,
    chart l r M N p L ρ (transformed c d z₀ z₁ L ρ Θ H x w) (J x w)

def errorCost (c d z₀ z₁ l r M N D C : ℝ) :=
  chartCost l r M N + oscCost c d (1/2) D C * |z₁-z₀|

variable {a b c d z₀ z₁ l r M N R D C L p ρ : ℝ}
  {Θ : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ} {J : ℝ → ℝ → ℂ}

theorem ChartData.cost_nonneg (h : ChartData a b c d z₀ z₁ l r M N R D C L p ρ Θ H J) :
    0 ≤ errorCost c d z₀ z₁ l r M N D C :=
  add_nonneg (chartCost_nonneg h.transverse h.chartAmp h.annuli)
    (mul_nonneg (oscCost_nonneg _ _ _ _ h.amp) (abs_nonneg _))

theorem ChartData.profile (h : ChartData a b c d z₀ z₁ l r M N R D C L p ρ Θ H J) :
    profile a b R (errorCost c d z₀ z₁ l r M N D C * (ρ*p^2/√L))
      (transformed c d z₀ z₁ L ρ Θ H - J) :=
  chart_profile h.transverse h.chartAmp h.annuli h.frequency h.phase h.amp h.scale h.large
    h.energyPos.le h.tail h.derivatives h.mainSupport h.localForm

theorem ChartData.transfer (h : ChartData a b c d z₀ z₁ l r M N R D C L p ρ Θ H J)
    (f : energy a b) {B k : ℝ}
    (ht : MemLp (applyKernel (transformed c d z₀ z₁ L ρ Θ H) f) 2 ∧
      ltwo (applyKernel (transformed c d z₀ z₁ L ρ Θ H) f) ≤ B*k*‖f‖) :
    MemLp (applyKernel (original z₀ z₁ L ρ Θ H) f) 2 ∧
      ltwo (applyKernel (original z₀ z₁ L ρ Θ H) f) ≤ B/√(2*π)*k*‖f‖ := by
  have hL : 0 < L := lt_of_lt_of_le (pow_pos (lt_of_lt_of_le zero_lt_one h.scale) 3) h.large
  obtain ⟨hi,he⟩ := kernel_angular_norm hL (original_continuous h.continuousPhase h.continuousAmp)
    (original_support h.supported)
    (original_transform h.output h.time h.continuousPhase h.continuousAmp h.supported) f ht.1
  refine ⟨hi, ?_⟩
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity),mul_comm _ (√(2*π)),← he]
  exact ht.2

theorem original_crude (h : ChartData a b c d z₀ z₁ l r M N R D C L p ρ Θ H J)
    {V : ℝ} (hV : 0 ≤ V) (hJ : ∀ x, |x| ≤ R → ∀ w ∈ Icc a b, ‖J x w‖ ≤ V*(√L*ρ))
    (f : energy a b) :
    MemLp (applyKernel (original z₀ z₁ L ρ Θ H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ Θ H) f) ≤
      (profileCost a b R * (errorCost c d z₀ z₁ l r M N D C + V) / √(2*π)) * (√L*ρ) * ‖f‖ := by
  have hp : profile a b R (V*(√L*ρ)) J := by
    intro x w hw
    refine ⟨fun hx => hJ x hx w hw,fun hx => ?_⟩
    rw [h.mainSupport x hx w hw,norm_zero]
    have hρ := h.energyPos
    positivity
  exact h.transfer f (expansion_crude h.input h.frequency h.cost_nonneg hV
    h.scale h.large h.energyPos h.energyLe (transformed_continuous h.continuousPhase h.continuousAmp)
    h.continuousMain hp h.profile f)

theorem original_refined {Ψ q u v : ℝ → ℝ → ℝ} {H₀ : ℝ → ℝ → ℂ}
    (h : ChartData a b c d z₀ z₁ l r M N R D C L p ρ Θ H (leading L ρ Ψ H₀))
    {m D₀ C₀ : ℝ} (hm : 0 < m) (hD : 0 ≤ D₀)
    {S : Set ℝ} (hs : IsCompact S) (hz : ∀ x ∉ S, ∀ w ∈ Icc a b, H₀ x w = 0)
    (hj : ∀ x ∈ S, phaseJet a b (Ψ x) (q x) (u x) (v x))
    (hΨ : ∀ x ∈ S, ∀ y ∈ S, mixed a b m D₀ ρ x y q u v)
    (hH : ∀ x ∈ S, amplitude a b C₀ p (H₀ x)) (f : energy a b) :
    MemLp (applyKernel (original z₀ z₁ L ρ Θ H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ Θ H) f) ≤
      ((profileCost a b R * errorCost c d z₀ z₁ l r M N D C + √(oscCost a b m D₀ (4*C₀^2)*π)) /
        √(2*π)) * √p * ‖f‖ :=
  h.transfer f (expansion_refined h.input h.frequency h.cost_nonneg h.scale h.large h.energyPos
    h.energyLe hm hD hs hz (transformed_continuous h.continuousPhase h.continuousAmp)
    h.continuousMain hj hΨ hH h.profile f)

#print axioms original_crude
#print axioms original_refined
end Flandrin.OpposingTemporal
