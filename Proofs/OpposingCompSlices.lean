module
public import OpposingCompHarmonic

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {e a b c d r δ μ ε L C : ℝ} {s : Params} {H : VAmplitude} {χ : ℝ → ℂ}

def sliceAmp (H : VAmplitude) (g : ℝ) : Amp := fun z W U => H ((W,z,U),g)

def sliceKernel (e : ℝ) (j n : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (s : Params) (θ g : ℝ) :=
  shellKernel e j χ n (withAngle (withG s g) θ) (sliceAmp H g)

theorem harmonic_bound (hp : Panel a b c d r) (hb : Band (shearB e) δ μ) (hd : 2*ε ≤ δ)
    (hε : ε ≤ 1/(8*shearB e)) (hs : Shell ε L s) (hh : ChartMask a b c d H)
    (j n : ℕ) (hχ : ContDiff ℝ ∞ χ) (θ : ℝ) (hC : 0 ≤ C)
    (hf : ∀ g ∈ gBand, Bound a b (sliceKernel e j n χ H s θ g) C) :
    Bound a b (harmonicFamily e j χ H n s θ) (4*C) := by
  let G := fun g U W z => atPhysicalG e j χ H n (withAngle s θ) (W,z,U) g
  let F := sliceKernel e j n χ H s θ
  have hc := physical_cont hp hb hd hε hs hh j n hχ
  have hi : jointly F := by
    have hg : Continuous (fun p : Physical × ℝ => G p.1.1 p.1.2.1 p.1.2.2 p.2) :=
      hc.comp (show Continuous (fun p : Physical × ℝ =>
        (θ,(p.1.2.2,p.2,p.1.2.1),p.1.1)) by fun_prop)
    exact (continuous_const (y:=((s.lambda*s.rho:ℝ):ℂ))).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f:=fun p : Physical => G p.1 p.2.1 p.2.2) hg continuous_const)
  have he : harmonicFamily e j χ H n s θ = fun U W => ∫ g in (-2:ℝ)..2, F g U W := by
    funext U W
    change (↑(s.lambda*s.rho):ℂ) * (∫ z in (1/2:ℝ)..2, ∫ g in (-2:ℝ)..2, G g U W z) =
      ∫ g in (-2:ℝ)..2, (↑(s.lambda*s.rho):ℂ) * ∫ z in (1/2:ℝ)..2, G g U W z
    rw [intervalIntegral.integral_const_mul,swap_intervals _ _ _ _ (F:=fun z g => G g U W z)
      (hc.comp (show Continuous (fun p : Plane => (θ,(W,p.1,U),p.2)) by fun_prop))]
  have hz (U : ℝ) (hu : U ∉ Icc c d) (g W : ℝ) : F g U W = 0 := by
    have hv (z : ℝ) := hh.outside (p:=(W,z,U)) (fun hx => hu hx.2.2) g
    simp only [F,sliceKernel,shellKernel,masked,sliceAmp,hv,zero_mul,intervalIntegral.integral_zero,
      mul_zero]
  rw [he,show (4:ℝ) = 2-(-2) by norm_num]
  apply nonres_interval_bound_dot (by norm_num) hi isCompact_Icc hz hC
  intro g _
  by_cases hg : g ∈ gBand
  · exact hf g hg
  have h₀ (U W : ℝ) : F g U W = 0 := by
    simp only [F,sliceKernel,shellKernel,masked,sliceAmp,hh.band _ _ hg,zero_mul,
      intervalIntegral.integral_zero,mul_zero]
  intro u
  have hu : applyKernel (F g) u = 0 := by
    funext x
    simp [applyKernel,h₀]
  rw [hu]
  exact ⟨MemLp.zero,by simpa [ltwo] using mul_nonneg hC (norm_nonneg u)⟩

variable {ι : Type} {J : ι → VAmplitude}
abbrev Slice (ι : Type) := ι × gBand × ℝ × ℕ
def family (J : ι → VAmplitude) (i : Slice ι) := sliceAmp (J i.1) i.2.1

theorem sliced (h : UniformChartMaskDot a b c d J) : Cutoffs a b c d (family J) := by
  let S := basicBox a b c d
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hg : IsCompact gBand :=
    isCompact_Icc.of_isClosed_subset gBand_closed (fun _ hx => abs_le.mp hx.2)
  have hc := constant_compact S hg (f:=fun i : Slice ι => (i.2.1:ℝ)) fun i => i.2.1.property
  refine ⟨(h.control.pre (fun i : Slice ι => i.1)).comp
    (pair (Control.fixed (Slice ι) hs contDiff_id) hc) (fun i _ hx => ⟨hx,i.2.1.property⟩),?_⟩
  obtain ⟨T,ht,hs',hz⟩ := h.space
  intro i
  refine (closure_minimal ?_ ht).trans hs'
  exact fun x hx => by by_contra hn; exact hx (hz i.1 x hn i.2.1)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

