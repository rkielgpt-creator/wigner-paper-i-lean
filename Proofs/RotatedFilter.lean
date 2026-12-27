module
public import PhysicalFilter
public import WignerMoments

@[expose] public section

/-! Complementary quadrature formula with the original oscillator rotation. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology FourierTransform
open scoped ComplexConjugate SchwartzMap

def rotatedProduct {h : ℝ} (hh : 0 < h) (t : ℝ) (f g : 𝓢(ℝ, ℂ)) (q : ℝ) : ℂ :=
  rotatedWave hh t f q * conj (rotatedWave hh t g q)

theorem betaPair_wigner (K : Set ℂ) {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) (t : ℝ) :
    betaPair K (fun z => wigner h f g z.re z.im) t =
    (∫ q, rotatedProduct hh t f g q) -
      (2:ℂ)⁻¹ * rampPair (chordSlice K t) (rotatedProduct hh t f g) := by
  have he : radonSlice (fun z => wigner h f g z.re z.im) t =ᵐ[volume] rotatedProduct hh t f g := by
    have hr := rotated_marginal hh t f g
    simp_rw [wignerLp_schwartz] at hr
    exact hr
  have hf := funext (Real.fourier_congr_ae he)
  rw [betaPair, integral_congr_ae he, rampPair, rampPair, hf]

theorem rotated_filtered_radon {K : Set ℂ} (hk : MeasurableSet K) (hv : volume K ≠ ⊤)
    {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) :
    (2 * (π:ℂ))⁻¹ * (∫ t in 0..2*π,
      ((∫ q, rotatedProduct hh t f g q) -
        (2:ℂ)⁻¹ * rampPair (chordSlice K t) (rotatedProduct hh t f g))) =
      inner ℂ (g.toLp 2 (volume : Measure ℝ)) (f.toLp 2) -
        ∫ z in K, wigner h f g z.re z.im := by
  simp_rw [← betaPair_wigner K hh f g]
  rw [physical_filtered_radon hk hv hh, ← wigner_total hh,
    ← integral_add_compl hk (wigner_plane_integrable hh f g), add_sub_cancel_left]

#print axioms betaPair_wigner
#print axioms rotated_filtered_radon
end Wigner.Fock
