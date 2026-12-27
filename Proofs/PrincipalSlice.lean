module
public import PrincipalChord

@[expose] public section

/-!
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of setup.tex 93, 106-116
(690a0efe). Use the physical slice equality in Account 5's InteriorRamp.
-/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
variable {V K : Set ℂ} {g : ℂ → ℂ} {a b t x : ℝ}

theorem principal_slice (hV : Convex ℝ V) (ho : IsOpen V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V)
    (hr : ∀ y ∈ Ioo a b, (g y).im = 0)
    (hL : chordSlice K t =ᵐ[volume] (Ioc a b).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u))
    (hx : x ∈ Ioo a b) :
    Tendsto (fun s : ℝ => (π⁻¹ * ∫ u : ℝ, if s < |x-u| then
      (chordSlice K t u).re / (x-u) else 0) / 2) (𝓝[>] 0)
      (𝓝 ((x - (a+b)/2)*(g x).re + π⁻¹ * ∫ u in a..b,
        Real.sqrt ((u-a)*(b-u)) * (((g u).re - (g x).re)/(x-u)))) := by
  apply (principal_chord hV ho hg ha hb hr hx).congr
  intro s
  rw [intervalIntegral.integral_of_le (hx.1.trans hx.2).le, ← integral_indicator measurableSet_Ioc,
    mul_div_assoc, ← integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards [hL] with u hu
  rw [hu]
  by_cases h : u ∈ Ioc a b
  · rw [indicator_of_mem h, indicator_of_mem h]
    by_cases he : s < |x-u| <;> simp [he, Complex.mul_re, Complex.mul_im]
    ring
  · simp [indicator_of_notMem h]

#print axioms principal_slice
end Wigner.Strip.Interior
