module
public import OpposingOffSource
public import OpposingLowRadialLift

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {ι : Type} {a b c d r δ μ ε L e : ℝ} {f : ι → Params}
  {H : ι → VAmplitude} {χ : ℝ → ℂ}

def phaseW (β : ℝ) (s : Params) (z U ξ W : ℝ) :=
  s.lambda * s.phase β z W U + s.M*(2*π*ξ*s.q)*W

theorem phaseW_deriv {s : Params} (hr : 0 < s.rho) (hq : 0 ≤ s.q)
    {U W : ℝ} (hu : 0 < U) (hw : 0 < W) (β z ξ : ℝ) :
    HasDerivAt (phaseW β s z U ξ)
      (s.M*size s ξ * model (pars β s z U ξ,W)) W := by
  rw [mul_assoc,mul_comm (size s ξ),pars_slope hu hw hq]
  exact phase_input_deriv hr hu hw

theorem phaseW_exact (hp : Panel a b c d r) (hb : Band (shearB e) δ μ)
    (hd : 2*ε ≤ δ) {s : Params} (hs : Shell ε L s)
    {z U g W : ℝ} (hz : z ∈ Icc (1/2:ℝ) 2) (hU : U ∈ Icc c d) (hg : g ∈ gBand)
    (hw : W ∈ Icc a b) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (ξ : ℝ) :
    atG e j χ H s (W,z,U) g * wave (2*π*ξ*inputScale s*W) =
    slice e j χ H s z U g W * wave (phaseW (shearB e) (withG s g) z U ξ W) := by
  have h := ((hs.within hg).valid (by linarith [hb.small])).mono hd
  have he := h.phase_in_time (p:=(W,z,U)) hb (hp.box (show (W,z,U) ∈ basicBox a b c d from ⟨hw,hz,hU⟩)).2.1
    ((hp.margin.trans hp.right).le.trans hU.1) ((hp.margin.trans hp.left).le.trans hw.1)
  change (withG s g).lambda * (withG s g).phase (shearB e) z W U =
    realPhase (shearB e) s (W,z,U) g at he
  rw [atG,phaseW,he,wave_add,input_phase_scale,mul_assoc]
  rfl

def smallRatio (β a d : ℝ) := min 1 (√a/(4*β*√d))

theorem fixed_decay (hp : Panel a b c d r)
    (hb : Band (shearB e) δ μ) (hd : 2*ε ≤ δ) (hs : ε ≤ 1/(8*shearB e))
    (hc : ∀ p ∈ disk (2*ε), ∀ z ∈ times,
      -timeC (shearB e) p z ∈ Ioo (1/(4*shearB e)) (5/shearB e))
    (hv : ∀ i, Shell ε L (f i)) (j : ℕ) (hχ : ContDiff ℝ ∞ χ)
    (hh : UniformChartMaskDot a b c d H) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      2*(f i).eta ≤ smallRatio (shearB e) a d * (f i).rho →
      ∀ (m k : ℤ), (f i).q = dyadic m → ∀ ξ : ℝ,
      (offBand (nearLeft (shearB e)) (nearRight (shearB e)) m k).value ξ ≠ 0 →
      ∀ z ∈ Icc (1/2:ℝ) 2, ∀ U g : ℝ,
      ‖∫ w in a..b, atG e j χ (H i) (f i) (w,z,U) g *
        wave (2*π*ξ*inputScale (f i)*w)‖ ≤ C/((f i).M*size (f i) ξ)^N := by
  obtain ⟨C,hC,hout⟩ := source_decay hp hb hd hs hv j hχ hh N
  refine ⟨C,hC,?_⟩
  intro i hη m k hq ξ hξ z hz U g
  have hR := zero_lt_one.trans_le (hv i).R
  have hq' := (hv i).q
  have hr := (hv i).rho
  have hM : 0 < (f i).M := by unfold Params.M Params.lambda; positivity
  have hsize := zero_lt_one.trans_le (size_one hq'.le ξ)
  by_cases hl : U ∈ Icc c d ∧ g ∈ gBand
  · have hu := (hp.margin.trans hp.right).trans_le hl.1.1
    have ha := hp.margin.trans hp.left
    let s := withG (f i) g
    have hdet : |s.detune| ≤ 2*(f i).eta := by
      change |(f i).eta*g| ≤ _
      rw [abs_mul,abs_of_pos (hv i).eta,mul_comm]
      exact mul_le_mul_of_nonneg_right hl.2.2 (hv i).eta.le
    have hγ := hc s.freq (disk_mem hq'.le (by change (f i).q ≤ 2*ε; linarith [(hv i).upper,hq'])
      (hdet.trans (by linarith [(hv i).small]))) z
      (show z ∈ times from ⟨by linarith [hz.1],by linarith [hz.2]⟩)
    have hη₁ : |s.detune| ≤ s.rho :=
      (hdet.trans hη).trans (mul_le_of_le_one_left hr.le (min_le_left _ _))
    have hη₂ := (hdet.trans hη).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
    have hp' := pars_bound (s:=s) (zero_lt_one.trans_le hb.base) hq'.le hu hl.1.2 hγ hr hη₁ ξ
    have he := hout i z hz U hl.1 g hl.2 _ hp' _ (mul_pos hM hsize)
      (phaseW (shearB e) s z U ξ)
      (fun _ hw => phaseW_deriv (s:=s) hr hq'.le hu (ha.trans_le hw.1) _ _ _)
      (fun _ hw => pars_gap (s:=s) hb.base ha hu hl.1.2 hγ hr hη₂ hq hξ hw.1)
    apply le_trans _ he
    exact le_of_eq (congrArg norm (intervalIntegral.integral_congr (fun W hW =>
      phaseW_exact hp hb hd (hv i) hz hl.1 hl.2 (by rwa [uIcc_of_le hp.input] at hW) j χ (H i) ξ)))
  · have hz' (W : ℝ) : atG e j χ (H i) (f i) (W,z,U) g = 0 := by
      have h0 : H i ((W,z,U),g) = 0 := by
        by_cases hg : g ∈ gBand
        · exact (hh.chartMask i).outside (fun h => hl ⟨h.2.2,hg⟩) g
        · exact hh.band i _ _ hg
      rw [atG,source_zero (x:=(Pars (f i),(W,z,U),g)) h0,zero_mul]
    simp only [hz',zero_mul,intervalIntegral.integral_zero,norm_zero]
    positivity

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
