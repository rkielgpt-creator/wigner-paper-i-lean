module
public import OpposingLowUniformPullback

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

attribute [local instance] Measure.Subtype.measureSpace
attribute [local instance] interval_volume
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

variable {J : ι → VAmplitude} {f : ι → Params}

/-- Full normalized angular integral, uniformly in any family of
dyadic masks with mixed jets bounded in the original coordinates. -/
theorem resonant_family (hp : Panel a b c d r) (e K : ℝ) :
    ∃ δ, 0 < δ ∧ ∀ (ι : Type) (L : ℝ) (j : ℕ) (χ : ℝ → ℂ)
      (J : ι → VAmplitude) (f : ι → Params),
      ContDiff ℝ ∞ χ → MaskFamily a b c d J →
      (∀ i, Shell δ L (f i)) → (∀ i, Scene (f i) K) →
      ∃ C, 1 ≤ C ∧ ∀ (i : ι) (n : ℕ),
        Bound a b (angularMean (harmonicFamily e j χ (J i) n (f i)))
          (C*((f i).rho/(f i).eta)) := by
  obtain ⟨R,hR,hc⟩ := resonant_bound hp (zero_lt_one.trans_le (shear_pos e))
  obtain ⟨δ,μ,δ₀,V,h₀,hR',h⟩ := domain_exists hp e K hR
  refine ⟨δ₀,h₀,?_⟩
  intro ι L j χ J f hχ hh hs hk
  let w (x : ι × ℝ) := withAngle (f x.1) x.2
  have hs' (x : ι × ℝ) : Shell δ₀ L (w x) := (hs x.1).angle x.2
  have hk' (x : ι × ℝ) : Scene (w x) K := (hk x.1).angle x.2
  have hv (x : ι × ℝ) : Pars (w x) ∈ arena δ₀ K := h.params (hs' x) (hk' x)
  have hr (x : ι × ℝ) : (w x).rho ≤ R := (hk' x).2.trans ((hs' x).small.trans hR')
  obtain ⟨C,hC,hu⟩ := hc (ι × ℝ) L V w _ (fun x => (hs' x).extend hR') hr
    (h.localized_family j hχ (hh.pre Prod.fst) hv)
  refine ⟨C,hC,?_⟩
  intro i n
  have hi := hh.member i
  have hp' := (hs i).rho
  have he := (hs i).eta
  apply (h.joint j n hχ hi (hs i) (hk i)).mean_bound isCompact_Icc
    (hi.zero_family e j n χ (f i)) (by positivity)
  intro θ
  rw [harmonicFamily,h.kernel_eq_g j n hχ hi ((hs i).angle θ) ((hk i).angle θ)]
  have ha := (hu (i,θ)).const (wave (-(n:ℝ)*θ))
  rw [norm_wave,one_mul] at ha
  exact ha

end Flandrin.OpposingTemporal.Stationary.Low
