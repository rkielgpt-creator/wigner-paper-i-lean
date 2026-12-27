module
public import OpposingLowRadial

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

variable {ζ : ℝ → ℂ} {E : Plane → ℂ} {c₀ : ℝ}

def radialRetained (e c₀ L : ℝ) (j : ℕ) (χ ζ : ℝ → ℂ) (E : Plane → ℂ)
    (H : VAmplitude) (R q η ρ : ℝ) (n : ℕ) :=
  let s : Params := ⟨R,q,η,1,ρ,0⟩
  radialKernel e j χ (remainingMask (shearB e) c₀ L ζ E H s) n s

theorem Domain.retained_eq (h : Domain e a b c d r δ μ δ₀ K V) (j n : ℕ)
    (hl : 16*shearB e ≤ L) (hc : 0 < c₀) (hχ : ContDiff ℝ ∞ χ) (hζ : Gate ζ)
    (hone : ∀ t, |t| ≤ 1 → ζ t = 1) (hE : ContDiff ℝ ∞ E)
    (hh : ChartMask a b c d H) {R q η ρ : ℝ}
    (hR : 1 ≤ R) (hq : 0 < q) (hq' : q ≤ δ₀) (he : 0 < η) (he' : η ≤ δ₀)
    (hr : 0 < ρ) (hr' : ρ ≤ η) (hk : q ≤ K*η) :
    radialRetained e c₀ L j χ ζ E H R q η ρ n = fun U W =>
    sphericalConstant * retained e c₀ L j χ ζ E H R q η ρ n U W := by
  let s : Params := ⟨R,q,η,1,ρ,0⟩
  have hb := shear_pos e
  rcases le_total (1/R) (q*η) with hi|hi
  · have hs : Shell δ₀ 1 s := ⟨le_rfl,hR,hq,hq',he,he',by simpa only [one_mul] using hi,
      by change |(1:ℝ)| ∈ Icc (1/2:ℝ) 2; norm_num,hr,hr'.trans (he'.trans h.le_one)⟩
    have hk' : Scene s K := ⟨hk,hr'⟩
    have hm := h.remaining_family (L:=L) (f:=fun _ : Unit => s)
      (fun _ => hs) (fun _ => hk') (by linarith) hc hζ hE hh
    exact h.radial_eq j n hχ (hm.member ()) hs hk'
  · have hz := deleted (s:=s) hb hl hR hq he hi hone hh c₀ E
    funext U W
    simp only [radialRetained,retained,show (⟨R,q,η,1,ρ,0⟩ : Params) = s from rfl,
      hz,radialKernel,radialAt,harmonicShell,angularMean,harmonicFamily,resonantShell,
      atPhysicalG,zero_mul,mul_zero,intervalIntegral.integral_zero]

/-- The same estimate on the manuscript's harmonic radial kernel,
including (2π)²/2 and with Iₙ under the z and g integrals. -/
theorem radial_low (hp : Panel a b c d r) (e K : ℝ) :
    ∃ δ, 0 < δ ∧ ∀ (L c₀ : ℝ) (j : ℕ) (χ ζ : ℝ → ℂ) (E : Plane → ℂ) (H : VAmplitude),
      16*shearB e ≤ L → 0 < c₀ → ContDiff ℝ ∞ χ → Gate ζ →
      (∀ t, |t| ≤ 1 → ζ t = 1) → ContDiff ℝ ∞ E →
      ContDiff ℝ ∞ H → tsupport H ⊆ interiorBox a b c d ×ˢ gBand →
      ∃ C, 1 ≤ C ∧ ∀ R q η ρ : ℝ, 1 ≤ R → 0 < q → q ≤ δ → 0 < η → η ≤ δ →
        0 < ρ → ρ ≤ η → q ≤ K*η → ∀ n : ℕ,
        Bound a b (radialRetained e c₀ L j χ ζ E H R q η ρ n) (C*(ρ/η)) := by
  obtain ⟨D,hD,hb⟩ := resonant_low hp e K
  obtain ⟨δ,μ,δ₀,V,h₀,hD',h⟩ := domain_exists hp e K hD
  refine ⟨δ₀,h₀,?_⟩
  intro L c₀ j χ ζ E H hl hc hχ hζ hone hE hs hsup
  obtain ⟨C,hC,hu⟩ := hb L c₀ j χ ζ E H hl hc hχ hζ hone hE hs hsup
  refine ⟨max 1 (‖sphericalConstant‖*C),le_max_left _ _,?_⟩
  intro R q η ρ hR hq hq' he he' hr hr' hk n
  rw [h.retained_eq j n hl hc hχ hζ hone hE (ChartMask.from_support hs hsup)
    hR hq hq' he he' hr hr' hk]
  have ha := (hu R q η ρ hR hq (hq'.trans hD') he (he'.trans hD') hr hr' hk n).const
    sphericalConstant
  rw [← mul_assoc] at ha
  exact ha.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Flandrin.OpposingTemporal.Stationary.Low
