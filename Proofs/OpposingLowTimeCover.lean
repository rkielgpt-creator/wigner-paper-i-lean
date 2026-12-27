module
public import OpposingLowTimeBand

@[expose] public section

/-! A single auxiliary physical annulus and disk covers the support
of every selected chart on the same panel, uniformly for ρ ≤ 1. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.InverseCutoff
open Flandrin.OpposingCutoff.Small (diskMask annularMask diskMask_one annularMask_one)
open scoped Interval ComplexConjugate
variable {a b c d r U V : ℝ} {p : Params} {H : VAmplitude}

theorem selectedWeight_cover (hp : Panel a b c d r) (hh : ChartMask a b c d H)
    (hR : 0 < p.R) (hq : 0 < p.q) (hr : 0 < p.rho) (hr' : p.rho ≤ 1)
    {e : ℝ} {ψE : ℝ → ℝ} {x : ℝ × ℝ} (h : selectedWeight e ψE H p U V x ≠ 0) :
    lowEnergyMask p.R p.q (√c) (√(max b d)) (U,V) = 1 := by
  have hc := hp.margin.trans hp.right
  have ha := hp.margin.trans hp.left
  have hb := ha.trans_le hp.input
  have hh' : (V/inputScale p,x.1/p.q,U/p.R) ∈ basicBox a b c d := by
    by_contra hx
    exact h (by rw [selectedWeight,hh.outside hx,zero_mul])
  have hu := hh'.2.2
  have hv := hh'.1
  have h₁ := annularMask_one (sqrt_pos.mpr hc) (sqrt_le_sqrt hu.1)
    (sqrt_le_sqrt (hu.2.trans (le_max_right b d)))
  rw [sq_sqrt (hc.le.trans hu.1)] at h₁
  have hy : V / (p.q*√p.R)^2 = p.rho^2 * (V/inputScale p) := by
    rw [mul_pow,sq_sqrt hR.le,inputScale]
    field_simp
  have hV : 0 ≤ V / (p.q*√p.R)^2 := hy.ge.trans'
    (mul_nonneg (sq_nonneg _) (ha.le.trans hv.1))
  have hV' : V / (p.q*√p.R)^2 ≤ max b d := by
    rw [hy]
    exact (mul_le_of_le_one_left (ha.le.trans hv.1) (pow_le_one₀ hr.le hr')).trans
      (hv.2.trans (le_max_left _ _))
  have h₂ := diskMask_one (sqrt_pos.mpr (hb.trans_le (le_max_left _ d))) (sqrt_nonneg _)
    (sqrt_le_sqrt hV')
  rw [sq_sqrt hV] at h₂
  rw [lowEnergyMask,retainedEnergyMask,inv_pow,inv_pow,sq_sqrt hR.le,
    inv_mul_eq_div,inv_mul_eq_div,h₁,h₂,Complex.ofReal_one,mul_one]

def selectedCoordinate (e : ℝ) (p : Params) (x : (ℝ × ℝ) × (ℝ × ℝ)) : VPoint :=
  ((x.2.2/inputScale p,x.1.1/p.q,x.2.1/p.R),gamma (shearB e) x.1.1 x.1.2/p.eta)

def selectedProfile (ψE : ℝ → ℝ) (H : VAmplitude) (p : Params) (x : VPoint) : ℂ :=
  H x * (ψE (x.1.2.2+p.rho^2*x.1.1) : ℂ)

theorem selectedWeight_control (hh : ChartMask a b c d H)
    {ψE : ℝ → ℝ} (hE : Continuous ψE) (e : ℝ) (p : Params) :
    let W := fun x : (ℝ × ℝ) × (ℝ × ℝ) => selectedWeight e ψE H p x.2.1 x.2.2 x.1
    Measurable W ∧ ∃ C : ℝ, ∀ x, ‖W x‖ ≤ C := by
  intro W
  have hh' := hh.smooth.continuous
  have hf : Continuous (selectedProfile ψE H p) := by
    refine hh'.mul (Complex.continuous_ofReal.comp (hE.comp ?_))
    exact (continuous_snd.comp (continuous_snd.comp continuous_fst)).add
      (continuous_const.mul (continuous_fst.comp continuous_fst))
  have hc : Measurable (selectedCoordinate e p) := by unfold selectedCoordinate gamma; fun_prop
  have hs : IsCompact (basicBox a b c d ×ˢ Icc (-2:ℝ) 2) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨hf.measurable.comp hc,|B|,?_⟩
  intro x
  let y := selectedCoordinate e p x
  change ‖selectedProfile ψE H p y‖ ≤ _
  by_cases h : y.1 ∈ basicBox a b c d
  · by_cases hg : y.2 ∈ gBand
    · exact (hB y ⟨h,abs_le.mp hg.2⟩).trans (le_abs_self _)
    · rw [selectedProfile,show H y = 0 from hh.band _ _ hg,zero_mul,norm_zero]
      exact abs_nonneg _
  · rw [selectedProfile,show H y = 0 from hh.outside h y.2,zero_mul,norm_zero]
    exact abs_nonneg _

end Flandrin.OpposingTemporal.Stationary.Low
