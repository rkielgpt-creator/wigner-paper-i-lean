module
public import ExteriorRadonLocal
public import CoherentPeriod

@[expose] public section

/-! Application to the trimmed exterior density with projection-local charts. The
upper bounds for the half-width and the continued factor are part of the
chart data. The physical unsplit Radon premise follows from inversion. -/

noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Wigner.Fock Wigner.Strip.Interior

variable {K : Set ℂ} {R δ ε m D A r ρ : ℝ} {l u : ℝ → ℝ}
    {G : ℝ → ℂ → ℂ} {χ ψ : ℝ → ℝ}

/-- A single trim scale works in both angular conventions. No angular
identity is required as an input. -/
theorem oval_charge_of_segmentRampCharts
    (hk : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hc : ∀ t, ∃ U V, SegmentRampChart R δ ε U V K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hm : 0 < m) (hD : 0 < D) (hA : 0 ≤ A) (hr : 0 < r)
    (hw : ∀ t, D ≤ u t - l t)
    (hg : ∀ t, ∀ y : ℝ, y ∈ Icc (l t) (u t) → m ≤ (G t y).re)
    (hF : ∀ t, ∀ y : ℝ, Metric.infDist y (lineProjection t '' K) ≤ r →
      ‖interiorF (G t) (l t) (u t) y‖ ≤ A)
    (hcont : ContinuousOn
      (fun p : ℝ × ℝ => interiorF (G p.1) (l p.1) (u p.1) p.2)
      {p | ovalLineDist K p ≤ r}) (hper : Function.Periodic G (2*π))
    (hρ : 0 < ρ) (hsmall : ρ ≤ ovalCollarRadius m D A r)
    (hmχ : Measurable χ) (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1) (hone : χ 0 = 1)
    (hcut : ∀ v, 3*ρ ≤ v → χ v = 0)
    (hmψ : Measurable ψ) (hψ : ∀ v, ψ v ∈ Icc (0:ℝ) 1)
    (hψ' : ∀ v, 2 ≤ v → ψ v = 1) :
    ∃ η : ℝ, 0 < η ∧ η < ρ/4 ∧
      (∀ᵐ z : ℂ, ρ ≤ Metric.infDist z K →
        (∫ t in (0:ℝ)..2*π, ψ (ovalDist K z t / η) *
          (ovalFamilyAlpha K l u G χ (t,lineProjection t z) - 1/4)) / (2*π) +
        (∫ t in (0:ℝ)..2*π, ovalFamilyGamma K l u G χ (t,lineProjection t z)) / (2*π) ≥ 1/2) ∧
      (∀ᵐ z : ℂ, ρ ≤ Metric.infDist z K →
        (meanRidge (ovalTrimSymbol K l u G χ ψ η) z).re +
        (meanRidge (ovalFamilyGamma K l u G χ) z).re ≥ 1/2) := by
  have hrad := segmentResponse_radon_exterior_ae hk hc hp hρ
  have hch (t : ℝ) : chordSlice K t =ᵐ[volume] (Ioc (l t) (u t)).indicator
      (fun y : ℝ => 2 * (↑(√((y-l t)*(u t-y))) : ℂ) * G t y) := by
    obtain ⟨_,_,h⟩ := hc t
    exact h.chord
  obtain ⟨_,_,h₀⟩ := hc 0
  have hM : 0 ≤ ε + 1 := add_nonneg h₀.error zero_le_one
  have hwidth (t : ℝ) : D ≤ u t - l t ∧ u t - l t ≤ 2*R := by
    obtain ⟨_,_,h⟩ := hc t
    exact ⟨hw t, by linarith [h.halfWidth]⟩
  have hfactor (t y : ℝ) (hy : y ∈ Icc (l t) (u t)) :
      m ≤ (G t y).re ∧ (G t y).re ≤ ε + 1 := by
    obtain ⟨_,_,h⟩ := hc t
    refine ⟨hg t y hy, ?_⟩
    have hbound := (Complex.re_le_norm _).trans (h.close _ (h.sub (h.mem_segment hy)))
    rw [Complex.sub_re, Complex.one_re] at hbound
    exact sub_le_iff_le_add.mp hbound
  obtain ⟨η,hη,hη',hcharge⟩ := ovalDensity_uniform_charge hk hne hconv hp hm hM hD hA hr
    hwidth hfactor hch hF hcont hper hρ hsmall hmχ hχ hone hcut hrad hmψ hψ hψ'
  have horder (t : ℝ) : l t ≤ u t := (sub_pos.mp (hD.trans_le (hw t))).le
  exact ⟨η,hη,hη',hcharge,oval_charge_meanRidge hp horder hper hcharge⟩

#print axioms oval_charge_of_segmentRampCharts
end Wigner.Oval
