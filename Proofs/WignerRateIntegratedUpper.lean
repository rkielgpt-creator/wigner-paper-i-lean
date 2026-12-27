module
public import WignerRateIntegratedAbsorb
public import ChordGeometry
public import ChordConvex
public import ChordCurvature
public import StripRadius
public import OvalExcessConverse
public import OvalLocalizationDilation
public import RateScaling

@[expose] public section

/-!
The sufficient direction of Paper I, Theorem 5.6 (p.31).
The strip width v, physical chart, perturbation tolerance, Mehler
surplus and diagonal comparison constant are all chosen before the profile
and observation parameter. The argument retains the actual L² Wigner form,
then the original unitary dilation to h=R⁻². The coefficient C can be 1
after decreasing the uniform neighborhood.
-/
noncomputable section
namespace Wigner.Strip.Chord
open Set MeasureTheory Real Wigner.Fock Wigner.Strip.Interior
open scoped Pointwise

set_option maxHeartbeats 2500000 in
theorem uniform_rate_physical_upper {s g : ℝ}
    (hs : 0 < s) (hc : s ≤ critical) (hg : 0 < g)
    (hbelow : g < Wigner.Fock.Rate.gamma s) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ f₀ : ℂ → ℂ,
      (∀ z : ℂ, |z.im| < s → f₀ (z+2*π) = f₀ z) →
      DifferentiableOn ℂ f₀ {z : ℂ | |z.im| < s} →
      (∀ t : ℝ, (f₀ t).im = 0) →
      (∀ z : ℂ, |z.im| < s → ‖f₀ z-1‖ ≤ ε₀) →
      ∃ hk : IsCompact (radialBody f₀), ∀ {h : ℝ} (hh : 0 < h),
        Wigner.Oval.localizationExcess hh hk ≤ exp (-g/h) := by
  obtain ⟨v,hv,hvs,hgv⟩ := Wigner.Fock.Rate.inner_width hs hc hbelow
  obtain ⟨σ,hσ,hσs⟩ := exists_between hvs
  obtain ⟨τ,hτ,hτs⟩ := exists_between hσs
  have hvc : v < critical := hvs.trans_le hc
  let η := (s-τ)/2
  have hη : 0 < η := half_pos (sub_pos.mpr hτs)
  have ht : 0 < τ := hv.trans (hσ.trans hτ)
  have hgap : τ+η < s := by unfold η;linarith
  obtain ⟨V,W,r,R,δ,L,C,e,hr,hR,hd,ho,hV,_,_,hin,hout,hL,hC,he,hchart⟩ :=
    radial_physical_chart ht hη hgap
  obtain ⟨e₁,h₁,hcurv⟩ := strip_curvature hs
  obtain ⟨e₂,h₂,hsp⟩ := rate_strip_uniform_bound hr.le hR hv hvc hσ hgv hd hC hL
  let ε := min 1 (min e (min e₁ e₂))/2
  have hε : 0 < ε := by unfold ε;positivity
  have hb' : ε < min 1 (min e (min e₁ e₂)) := half_lt_self (by positivity)
  obtain ⟨heps,hb''⟩ := lt_min_iff.mp hb'
  obtain ⟨h₀,h₀'⟩ := lt_min_iff.mp hb''
  obtain ⟨h₁',h₂'⟩ := lt_min_iff.mp h₀'
  refine ⟨ε,hε,?_⟩
  intro f₀ hp₀ hf₀ hre₀ herr₀
  obtain ⟨f,hp,hf,hre,herr,hbody,_⟩ := extend_radius hs hp₀ hf₀ hre₀ herr₀
  rw [←hbody]
  obtain ⟨hd₁,hd₂,hpos⟩ := hcurv hε.le h₁' hf herr
  obtain ⟨hconv,_⟩ := convex_of_polar_curvature hp hd₁ hd₂ hpos
  obtain ⟨hk,hzero,A,B,G,ha,hb,hG,ma,mb,hbound,hreal⟩ :=
    hchart hε.le h₀ hp hf herr hre hconv
  have hU : IsOpen {t : ℂ | |t.im| < τ} := isOpen_lt Complex.continuous_im.abs continuous_const
  have hband : angleBand σ ⊆ {t : ℂ | |t.im| < τ} :=
    fun _ h => lt_of_le_of_lt h hτ
  refine ⟨hk,?_⟩
  intro h hh
  apply (Wigner.Oval.localizationExcess_le_iff hh hk).2
  refine ⟨(exp_pos _).le,?_⟩
  exact hsp hε.le h₂'.le (a := fun t => (A t).re) (b := fun t => (B t).re)
    hk hU hband ho hV hin hout hG ha hb ma mb (fun z hz => hbound z (hband hz))
    (fun t => by
      obtain ⟨ea,eb,la,lb,_⟩ := hreal t
      exact ⟨ea,eb,la,lb⟩)
    (fun t => (hreal t).2.2.2.2.1.subset) (fun t => (hreal t).2.2.2.2.2) hzero hh

/-- The actual scalar spectral excess at h=1 on the dilated physical
body. In particular the paper's estimate holds for every radius ≥1. -/
theorem uniform_rate_dilation_upper {s g : ℝ}
    (hs : 0 < s) (hc : s ≤ critical) (hg : 0 < g)
    (hbelow : g < Wigner.Fock.Rate.gamma s) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ f : ℂ → ℂ,
      (∀ z : ℂ, |z.im| < s → f (z+2*π) = f z) →
      DifferentiableOn ℂ f {z : ℂ | |z.im| < s} →
      (∀ t : ℝ, (f t).im = 0) →
      (∀ z : ℂ, |z.im| < s → ‖f z-1‖ ≤ ε₀) →
      ∃ hk : IsCompact (radialBody f), ∀ R : ℝ, 1 ≤ R →
        Wigner.Oval.localizationExcess (h:=1) zero_lt_one (hk.smul R) ≤ exp (-g*R^2) := by
  obtain ⟨ε,hε,H⟩ := uniform_rate_physical_upper hs hc hg hbelow
  refine ⟨ε,hε,?_⟩
  intro f hp hf hr he
  obtain ⟨hk,hK⟩ := H f hp hf hr he
  refine ⟨hk,?_⟩
  intro R hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hh : 0 < (R^2)⁻¹ := by positivity
  rw [Wigner.Oval.localization_dilation_excess hR₀ hk]
  have h := hK hh
  simpa only [div_inv_eq_mul] using h

#print axioms uniform_rate_physical_upper
#print axioms uniform_rate_dilation_upper
end Wigner.Strip.Chord

namespace Wigner.Oval.StripProfile
open Real Set Topology Wigner.Fock Wigner.Strip.Chord Wigner.Strip.Interior

/-- The sufficient direction in the exact profile/excess language of
RateScaling, with distance measured on the actual open strip. The constants
are independent of the profile, symmetry and boundary flags, and R. -/
theorem uniform_rate_upper {s g : ℝ} (symm boundary : Prop)
    (hs : 0 < s) (hc : s ≤ critical) (hg : 0 < g)
    (hbelow : g < Wigner.Fock.Rate.gamma s) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ P : StripProfile s symm boundary, dist P diskProfile < ε →
      ∀ R : ℝ, 1 ≤ R → P.excess hs R ≤ C*exp (-g*R^2) := by
  obtain ⟨ε,hε,H⟩ := uniform_rate_dilation_upper hs hc hg hbelow
  refine ⟨ε,1,hε,zero_lt_one,?_⟩
  intro P hP
  have herr (z : ℂ) (hz : |z.im| < s) : ‖P.F z-1‖ ≤ ε := by
    have h := BoundedContinuousFunction.dist_coe_le_dist (f := P.restriction)
      (g := (diskProfile (s:=s) (symm:=symm) (boundary:=boundary)).restriction) ⟨z,hz⟩
    change dist (P.F z) 1 ≤ dist P diskProfile at h
    rw [dist_eq_norm] at h
    exact h.trans hP.le
  obtain ⟨hk,hK⟩ := H P.F P.periodic P.holomorphic P.real_on_real herr
  intro R hR
  rw [one_mul]
  unfold excess
  exact hK R hR

#print axioms uniform_rate_upper
end Wigner.Oval.StripProfile
