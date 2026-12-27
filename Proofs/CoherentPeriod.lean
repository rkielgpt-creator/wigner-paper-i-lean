module
public import CoherentAverage
public import ExteriorDensity

@[expose] public section

/-! Exact normalization bridge between the two full angular intervals. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Wigner.Fock Wigner.Strip.Interior

theorem meanRidge_re_period (j : ℝ × ℝ → ℝ) (z : ℂ)
    (hp : Function.Periodic (fun t => j (t,lineProjection t z)) (2*π)) :
    (meanRidge j z).re = (∫ t in (0:ℝ)..2*π, j (t,lineProjection t z))/(2*π) := by
  unfold meanRidge
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    intervalIntegral.integral_ofReal]
  have he := hp.intervalIntegral_add_eq (-π) 0
  rw [show -π+2*π=π by ring, zero_add] at he
  rw [he, show (2*(π:ℂ))⁻¹ = ↑((2*π:ℝ)⁻¹) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.ofReal_re]
  ring

variable {K : Set ℂ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ} {χ ψ : ℝ → ℝ} {η : ℝ}

theorem ovalGamma_projected_periodic
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hw : ∀ t, l t ≤ u t) (hper : Function.Periodic G (2*π)) (z : ℂ) :
    Function.Periodic (fun t => ovalFamilyGamma K l u G χ (t,lineProjection t z)) (2*π) := by
  intro t
  have ht : lineProjection (t+2*π) = lineProjection t := by
    funext w
    simp [lineProjection, cos_add_two_pi,sin_add_two_pi]
  have he : Icc (l (t+2*π)) (u (t+2*π)) = Icc (l t) (u t) := by
    rw [← hp, ← hp, ht]
  have hl := congrArg sInf he
  have hu := congrArg sSup he
  rw [csInf_Icc (hw _),csInf_Icc (hw _)] at hl
  rw [csSup_Icc (hw _),csSup_Icc (hw _)] at hu
  simp [ovalFamilyGamma,ovalGamma,ht,hl,hu,hper t]

theorem ovalTrim_projected_periodic
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hw : ∀ t, l t ≤ u t) (hper : Function.Periodic G (2*π)) (z : ℂ) :
    Function.Periodic (fun t => ovalTrimSymbol K l u G χ ψ η (t,lineProjection t z)) (2*π) := by
  intro t
  have ht : lineProjection (t+2*π) = lineProjection t := by
    funext w
    simp [lineProjection, cos_add_two_pi,sin_add_two_pi]
  have ha := ovalFamilyAlpha_periodic hp hw hper χ z t
  unfold ovalTrimSymbol
  dsimp only at ha ⊢
  rw [ha]
  simp [ovalLineDist,ht]

/-- Transfer the exact full-period charge of the actual split into the
coherent symbol convention. -/
theorem oval_charge_meanRidge
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hw : ∀ t, l t ≤ u t) (hper : Function.Periodic G (2*π))
    {ρ : ℝ}
    (hcharge : ∀ᵐ z : ℂ, ρ ≤ Metric.infDist z K →
      (∫ t in (0:ℝ)..2*π, ψ (ovalDist K z t / η) *
        (ovalFamilyAlpha K l u G χ (t,lineProjection t z) - 1/4)) / (2*π) +
      (∫ t in (0:ℝ)..2*π, ovalFamilyGamma K l u G χ (t,lineProjection t z)) / (2*π) ≥ 1/2) :
    ∀ᵐ z : ℂ, ρ ≤ Metric.infDist z K →
      (meanRidge (ovalTrimSymbol K l u G χ ψ η) z).re +
      (meanRidge (ovalFamilyGamma K l u G χ) z).re ≥ 1/2 := by
  filter_upwards [hcharge] with z hz hd
  rw [meanRidge_re_period _ _ (ovalTrim_projected_periodic hp hw hper z),
    meanRidge_re_period _ _ (ovalGamma_projected_periodic hp hw hper z)]
  exact hz hd

#print axioms meanRidge_re_period
#print axioms oval_charge_meanRidge
end Wigner.Oval
