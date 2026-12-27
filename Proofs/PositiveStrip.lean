module
public import ChordGeometry
public import ChordBoundary
public import ChordConvex
public import ChordCurvature
public import StripRadius
public import SharpSpectrum

@[expose] public section

/-!
# Positive direction of the angular strip theorem

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's strip.tex at 5c22cd01, lines 3-17 and 68 onward. The operator
argument is Account 5's strip_spectral_gap at 55574d6b, used unchanged.
The ε bound below is the pointwise expression for the strip norm bound.
-/
noncomputable section
namespace Wigner.Strip.Chord
open Set MeasureTheory Real Wigner.Fock Wigner.Strip.Interior

set_option maxHeartbeats 2500000 in
theorem positive_strip {s : ℝ} (hs : log 2 / 2 < s) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ d : ℝ → ℝ,
    (∀ h, 0 < h → 0 < d h) ∧
    (∃ R c : ℝ, 1 < R ∧ 0 < c ∧ ∀ h, d h = 1/4 * (c * min h 1 * exp (-R^2/h))) ∧
    ∀ f : ℂ → ℂ, (∀ z : ℂ, |z.im| < s → f (z + 2 * π) = f z) →
      DifferentiableOn ℂ f {z : ℂ | |z.im| < s} →
      (∀ t : ℝ, (f t).im = 0) →
      (∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε₀) →
      let r := fun t : ℝ => (f t).re
      (∀ t : ℝ, 0 < r t ∧ 0 < r t ^ 2 + 2 * deriv r t ^ 2 - r t * deriv (deriv r) t) ∧
      range (polarPoint f) = frontier (radialBody f) ∧
      (∀ t : ℝ, let X := fun x => (polarPoint f x).re
                let Y := fun x => (polarPoint f x).im
                0 < (deriv X t)^2 + (deriv Y t)^2 ∧
                0 < deriv X t * deriv (deriv Y) t - deriv Y t * deriv (deriv X) t) ∧
      StrictConvex ℝ (radialBody f) ∧ Convex ℝ (radialBody f) ∧ (0 : ℂ) ∈ interior (radialBody f) ∧
      ∃ hk : IsCompact (radialBody f), ∀ {h : ℝ} (hh : 0 < h),
        IsSelfAdjoint (localization hh hk) ∧
        spectrum ℂ (localization hh hk) = (algebraMap ℝ ℂ) '' spectrum ℝ (localization hh hk) ∧
        (spectrum ℝ (localization hh hk)).Nonempty ∧
        sSup (spectrum ℝ (localization hh hk)) ≤ 1 - d h := by
  change critical < s at hs
  have hcrit : 0 < critical := half_pos (log_pos (by norm_num))
  obtain ⟨σ,hσ,hσs⟩ := exists_between hs
  obtain ⟨τ,hτ,hτs⟩ := exists_between hσs
  let η := (s-τ)/2
  have hη : 0 < η := half_pos (sub_pos.mpr hτs)
  have ht := (hcrit.trans hσ).trans hτ
  have hgap : τ + η < s := by unfold η; linarith
  obtain ⟨V,W,r,R,δ,L,C,e,hr,hR,hd,ho,hv,_,_,hin,hout,hL,hC,he,hchart⟩ :=
    radial_physical_chart ht hη hgap
  obtain ⟨e₁,h₁,hcurv⟩ := strip_curvature (hcrit.trans hs)
  obtain ⟨e₂,h₂,d,hdp,⟨c,hc,hform⟩,hsp⟩ :=
    strip_spectral_gap (zero_lt_one.trans hr) hR hσ hd hC hL
  let ε := min 1 (min e (min e₁ e₂)) / 2
  have hε : 0 < ε := by unfold ε; positivity
  have hb' : ε < min 1 (min e (min e₁ e₂)) := half_lt_self (by positivity)
  obtain ⟨heps,hb''⟩ := lt_min_iff.mp hb'
  obtain ⟨h₀,h₀'⟩ := lt_min_iff.mp hb''
  obtain ⟨h₁',h₂'⟩ := lt_min_iff.mp h₀'
  refine ⟨ε,hε,d,hdp,⟨R,c,hr.trans hR,hc,hform⟩,?_⟩
  intro f₀ hp₀ hf₀ hre₀ herr₀
  obtain ⟨f,hp,hf,hre,herr,hbody,hrad⟩ :=
    extend_radius (hcrit.trans hs) hp₀ hf₀ hre₀ herr₀
  have hpoint : polarPoint f = polarPoint f₀ := by
    funext t
    unfold polarPoint
    rw [show (f t).re = (f₀ t).re from congrFun hrad t]
  rw [← hbody, ← hrad, ← hpoint]
  intro ρ
  obtain ⟨hd₁,hd₂,hpos⟩ := hcurv hε.le h₁' hf herr
  obtain ⟨hconv,hstrict⟩ := convex_of_polar_curvature hp hd₁ hd₂ hpos
  have hl (t : ℝ) : 1 - ε ≤ (f t).re := by
    have hu : |(t : ℂ).im| < s := by simpa using hcrit.trans hs
    have h := (Complex.abs_re_le_norm _).trans (herr t hu)
    rw [Complex.sub_re,Complex.one_re,abs_le] at h
    linarith
  have hfront := range_polarPoint hp hd₁.continuous (sub_pos.mpr heps) hl hconv
  obtain ⟨hk,hzero,A,B,G,ha,hb,hG,ma,mb,hbound,hreal⟩ :=
    hchart hε.le h₀ hp hf herr hre hconv
  refine ⟨hpos,hfront,polarPoint_regular (f := f) hd₁ hd₂ hpos,hstrict hfront,hconv,hzero,hk,?_⟩
  have hU : IsOpen {t : ℂ | |t.im| < τ} := isOpen_lt Complex.continuous_im.abs continuous_const
  have hband : angleBand σ ⊆ {t : ℂ | |t.im| < τ} :=
    fun _ h => lt_of_le_of_lt h hτ
  intro h hh
  exact hsp hε.le h₂'.le (a := fun t => (A t).re) (b := fun t => (B t).re)
    hk hU hband ho hv hin hout hG ha hb ma mb (fun z hz => hbound z (hband hz))
    (fun t => by
      obtain ⟨ea,eb,la,lb,_⟩ := hreal t
      exact ⟨ea,eb,la,lb⟩)
    (fun t => (hreal t).2.2.2.2.1.subset) (fun t => (hreal t).2.2.2.2.2) hzero hh

#print axioms positive_strip
end Wigner.Strip.Chord
