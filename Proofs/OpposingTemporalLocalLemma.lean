module
public import OpposingTemporalLocalThreshold
public import OpposingTemporalLocalPerturbation
public import OpposingTemporalLocalAmplitude

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

/-!
Local, uniform versions of all three estimates in Lemma 6.2. Each
threshold is fixed before the indexed family, and each estimate has
constants fixed before the family index, the packet and the input.
-/
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
attribute [local instance] Measure.Subtype.measureSpace

variable {a b c d z₀ z₁ r μ A ε η T : ℝ} {ι : Type}
  {q : Setup a b c d z₀ z₁ r μ A} {ρ : ι → ℝ} {α γ : ι → ℝ → ℝ} {φ : ι → ℝ → ℝ → ℝ}

/-- A uniform local derivative bound supplies a finite C² bound. -/
theorem field_size (h : Control (fieldBox a b c d r) (fun i => Function.uncurry (φ i))) :
    ∃ T : ℝ, 1 ≤ T ∧ SmallField a b c d r φ T := by
  obtain ⟨K,hK,hk⟩ := h.up 2
  exact ⟨K,hK,h,fun i n hn x hx => hk n hn i x hx⟩

/-- The ancillary time bounds can always be chosen from local controls. -/
theorem time_bounds (hab : a ≤ b) (hcd : c ≤ d) (hz : z₀ ≤ z₁) (hr : 0 < r) (hm : 0 < μ)
    (ha : Control (collar z₀ z₁ r) α) (hc : Control (collar z₀ z₁ r) γ)
    (hp : ∀ i, 0 < ρ i) (hl : ∀ i, ρ i ≤ 1)
    (h₁ : ∀ i, ∀ z ∈ collar z₀ z₁ r, μ ≤ deriv (α i) z)
    (h₂ : ∀ i, ∀ z ∈ collar z₀ z₁ r, μ ≤ deriv (γ i) z) :
    ∃ A, ∃ s : Setup a b c d z₀ z₁ r μ A, TimeData s ρ α γ ∧ Curve z₀ z₁ r ρ α (A+1) := by
  obtain ⟨U,_,hu⟩ := ha.value
  obtain ⟨V,_,hv⟩ := hc.der.value
  obtain ⟨B,_,hb⟩ := hc.der.der.value
  obtain ⟨D,_,hd⟩ := ha.der.der.value
  apply Filter.Eventually.exists (f:=atTop)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop U,eventually_ge_atTop V,
    eventually_ge_atTop B,eventually_ge_atTop D] with K hK u v b' d'
  simp only [Real.norm_eq_abs] at hu hv hb hd
  refine ⟨⟨hab,hcd,hz,hr,hm,hK⟩,
    ⟨ha,hc,hp,hl,h₁,h₂,fun i z hx => (hu i z hx).trans u,
      fun i z hx => (hv i z hx).trans v,fun i z hx => (hb i z hx).trans b'⟩,?_⟩
  exact fun i z hx => add_le_add ((hd i z hx).trans d') (pow_le_one₀ (hp i).le (hl i))

theorem first (q : Setup a b c d z₀ z₁ r μ A) (he : 0 ≤ η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ι : Type) (ρ : ι → ℝ) (α γ : ι → ℝ → ℝ) (φ : ι → ℝ → ℝ → ℝ),
      TimeData q ρ α γ → Curve z₀ z₁ r ρ α η → SmallField a b c d r φ ε →
      ∀ C, ∃ K, ∀ i, ∀ (p L : ℝ) (H : ℝ → ℝ → ℝ → ℂ),
        Packet a b c d z₀ z₁ C L p (ρ i) H →
        ∀ f : energy a b,
          MemLp (applyKernel (original z₀ z₁ L (ρ i)
            (temporalPhase (α i) (γ i) (φ i) (ρ i)) H) f) 2 ∧
          ltwo (applyKernel (original z₀ z₁ L (ρ i)
            (temporalPhase (α i) (γ i) (φ i) (ρ i)) H) f) ≤ K * (√L*ρ i) * ‖f‖ :=
  ⟨q.threshold η,q.threshold_pos he,fun _ _ _ _ _ h hc hf => (h.rough he hc hf).first⟩

theorem unit (q : Setup a b c d z₀ z₁ r μ A) (he : 0 ≤ η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ι : Type) (α γ : ι → ℝ → ℝ) (φ : ι → ℝ → ℝ → ℝ),
      TimeData q (fun _ => 1) α γ → Curve z₀ z₁ r (fun _ => 1) α η →
      SmallField a b c d r φ ε →
      ∀ C, ∃ K J, ∀ i, ∀ (p L : ℝ) (H : ℝ → ℝ → ℝ → ℂ),
        Packet a b c d z₀ z₁ C L p 1 H →
        estimates a b z₀ z₁ L p 1 K J (temporalPhase (α i) (γ i) (φ i) 1) H :=
  ⟨q.threshold η,q.threshold_pos he,fun _ _ _ _ h hc hf =>
    (h.rough he hc hf).unit_both (fun _ => rfl)⟩

/-- A fixed C² bound T on φ/ρ² determines a positive curvature threshold.
The other derivative bounds on φ/ρ² need only be uniform in the family. -/
theorem scaled (q : Setup a b c d z₀ z₁ r μ A) (hT : 0 ≤ T) :
    ∃ η : ℝ, 0 < η ∧ ∀ (ι : Type) (ρ : ι → ℝ) (α γ : ι → ℝ → ℝ) (φ : ι → ℝ → ℝ → ℝ),
      TimeData q ρ α γ → Curve z₀ z₁ r ρ α η → SmallField a b c d r (normalize ρ φ) T →
      ∀ C, ∃ K J, ∀ i, ∀ (p L : ℝ) (H : ℝ → ℝ → ℝ → ℂ),
        Packet a b c d z₀ z₁ C L p (ρ i) H →
        estimates a b z₀ z₁ L p (ρ i) K J (temporalPhase (α i) (γ i) (φ i) (ρ i)) H :=
  ⟨q.threshold T,q.threshold_pos hT,fun _ _ _ _ _ h hc hf =>
    (h.scaled hT hc hf).both (h.scale hT hf)⟩

#print axioms first
#print axioms unit
#print axioms scaled
#print axioms perturbation

end Flandrin.OpposingTemporal.Stationary.Local
