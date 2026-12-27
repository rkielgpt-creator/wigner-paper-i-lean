module
public import OpposingLowPhysicalG

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

attribute [local instance] Measure.Subtype.measureSpace
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

theorem Shell.extend {δ' : ℝ} (h : Shell δ L s) (hd : δ ≤ δ') : Shell δ' L s :=
  ⟨h.big,h.R,h.q,h.upper.trans hd,h.eta,h.small.trans hd,h.inner,h.g,h.rho,h.rho_le⟩

/-- The signed near-shell, near-critical low tube at fixed angle. The
bound is uniform in the angular parameter and in the harmonic. It
holds on the whole indicated range, including λη² ≤ 1 and critical
points outside the support. No hypotheses on derivatives of the
transformed phase, inverse map or physical Gaussian are required. -/
theorem resonant_shell (hp : Panel a b c d r) (e K : ℝ) :
    ∃ δ, 0 < δ ∧ ∀ (L : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude),
      ContDiff ℝ ∞ χ → ChartMask a b c d H →
      ∃ C, 1 ≤ C ∧ ∀ s : Params, Shell δ L s → Scene s K → ∀ n : ℕ,
        Bound a b (resonantShell e j χ H n s) (C*(s.rho/s.eta)) := by
  obtain ⟨R,hR,hc⟩ := resonant_bound hp (zero_lt_one.trans_le (shear_pos e))
  obtain ⟨δ,μ,δ₀,V,h₀,hR',h⟩ := domain_exists hp e K hR
  refine ⟨δ₀,h₀,?_⟩
  intro L j χ H hχ hh
  let ι := {s : Params // Shell δ₀ L s ∧ Scene s K}
  let f : ι → Params := Subtype.val
  have hs (i : ι) : Shell R L (f i) := i.property.1.extend hR'
  have hv (i : ι) : Pars (f i) ∈ arena δ₀ K := h.params i.property.1 i.property.2
  have hr (i : ι) : (f i).rho ≤ R := i.property.2.2.trans (hs i).small
  obtain ⟨C,hC,hu⟩ := hc ι L V f _ hs hr (h.localized j hχ hh hv)
  refine ⟨C,hC,?_⟩
  intro s hs' hg n
  rw [h.kernel_eq_g j n hχ hh hs' hg]
  have ha := (hu ⟨s,hs',hg⟩).const (wave (-(n:ℝ)*s.theta))
  rw [norm_wave,one_mul] at ha
  exact ha

end Flandrin.OpposingTemporal.Stationary.Low
