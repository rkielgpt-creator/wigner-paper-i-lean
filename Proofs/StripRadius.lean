module
public import ChordBody

@[expose] public section

/-!
# Restricting the periodicity hypothesis to the original open strip

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, strip.tex at 5c22cd01,
lines 3-6. Values outside the strip have no effect on the body or its jets.
-/
open Set Real
noncomputable section
namespace Wigner.Strip.Chord

theorem extend_radius {s ε : ℝ} {f : ℂ → ℂ} (hs : 0 < s)
    (hp : ∀ z : ℂ, |z.im| < s → f (z + 2 * π) = f z)
    (hf : DifferentiableOn ℂ f {z : ℂ | |z.im| < s})
    (hr : ∀ t : ℝ, (f t).im = 0)
    (he : ∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε) :
    ∃ g : ℂ → ℂ, Function.Periodic g (2 * π) ∧
      AnalyticOnNhd ℂ g {z : ℂ | |z.im| < s} ∧ (∀ t : ℝ, (g t).im = 0) ∧
      (∀ z : ℂ, |z.im| < s → ‖g z - 1‖ ≤ ε) ∧
      radialBody g = radialBody f ∧ (fun t : ℝ => (g t).re) = (fun t : ℝ => (f t).re) := by
  let S := {z : ℂ | |z.im| < s}
  have ho : IsOpen S := isOpen_lt Complex.continuous_im.abs continuous_const
  let g := S.indicator f
  have hg : EqOn g f S := fun _ hx => indicator_of_mem hx _
  have ht (t : ℝ) : g t = f t := hg (show (t : ℂ) ∈ S by simpa [S] using hs)
  have hpt : polarPoint g = polarPoint f := by ext t; simp [polarPoint,ht]
  refine ⟨g,?_,(hf.congr hg).analyticOnNhd ho,fun t => by rw [ht,hr],
    fun z hz => by rw [hg hz]; exact he z hz,by unfold radialBody; rw [hpt],
    funext fun t => congrArg Complex.re (ht t)⟩
  intro z
  have h : (z + 2 * (π : ℂ)) ∈ S ↔ z ∈ S := by simp [S]
  by_cases hz : z ∈ S
  · rw [hg (h.mpr hz),hg hz,hp z hz]
  · unfold g
    rw [indicator_of_notMem (mt h.mp hz),indicator_of_notMem hz]

#print axioms extend_radius
end Wigner.Strip.Chord
