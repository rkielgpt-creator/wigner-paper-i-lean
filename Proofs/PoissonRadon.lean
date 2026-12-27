module
public import AbelRadon
public import PoissonConvolution

@[expose] public section

/-! The real-space regularized operator on physical Schwartz pairs. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology FourierTransform
open scoped SchwartzMap

def chordRamp (s : ℝ) (K : Set ℂ) (t x : ℝ) : ℂ :=
  ∫ u : ℝ, chordSlice K t u *
    (((s^2-(x-u)^2)/(π*(s^2+(x-u)^2)^2) : ℝ) : ℂ)

theorem poisson_rotated {K : Set ℂ} (hk : MeasurableSet K) (hv : volume K ≠ ⊤)
    {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun s => (2 : ℂ)⁻¹ * ∫ t in Ioo (-π) π,
      (2 * (π:ℂ))⁻¹ * ∫ x, chordRamp s K t x * rotatedProduct hh t f g x)
      (𝓝[>] 0) (𝓝 (∫ z in K, wigner h f g z.re z.im)) := by
  apply (abel_rotated hk hv hh f g).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he (t : ℝ) : abelLine s (chordSlice K t) (rotatedProduct hh t f g) =
      (2 * (π:ℂ))⁻¹ * ∫ x, chordRamp s K t x * rotatedProduct hh t f g x := by
    have hL : Integrable (chordSlice K t) :=
      radonSlice_integrable ((integrable_indicator_iff hk).mpr (integrableOn_const hv)) t
    have hP : Integrable (rotatedProduct hh t f g) :=
      (radonSlice_integrable (plane_wigner_integrable hh f g) t).congr (rotated_marginal hh t f g)
    exact abelLine_convolution hs hL hP
  simp_rw [he]

#print axioms poisson_rotated
end Wigner.Fock
