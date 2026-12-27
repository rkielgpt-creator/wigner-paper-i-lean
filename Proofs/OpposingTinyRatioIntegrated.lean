module
public import OpposingTinyRatioPacket

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
open Flandrin.OpposingByParts
namespace TinyRatio
attribute [local instance] Measure.Subtype.measureSpace


variable {ι : Type} {β a b c d r δ μ A ε η T L v : ℝ}

def slice (f : ι → Params) (i : ι × ↥gBand) := withG (f i.1) i.2

theorem integrated (h : Chart β a b c d r δ μ A)
    {f : ι → Params} {F R : ι → VAmplitude} {S : Set Physical}
    (hd : 2*v ≤ δ) (hs : ∀ i, Shell v L (f i))
    (hS : IsClosed S) (hi : S ⊆ interiorBox a b c d)
    (hspace : ∀ i p, p ∉ S → ∀ g, F i (p,g) = 0)
    (hann : ∀ i p g, g ∉ gBand → F i (p,g) = 0)
    (hFs : ∀ i, ContDiff ℝ ∞ (F i)) (hFc : Control (nonresPanelDot a b c d) F)
    (hRs : ∀ i, ContDiff ℝ ∞ (R i)) (hRc : Control (nonresPanelDot a b c d) R)
    (hRi : ∀ i x, x ∈ nonresPanelDot a b c d →
      R i x*(lowNonresNormalizedDerivativeDot β (nonresChartDot (f i) x):ℂ) = 1)
    (hv : ∀ i, Valid δ (slice f i))
    (ht : Data h.setup (fun i => (slice f i).rho) (fun i => (slice f i).alphaZ β)
      (fun i => (slice f i).gammaZ β) (fun i => (slice f i).field) ε η)
    (hg : Scaled h.setup (fun i => (slice f i).rho) (fun i => (slice f i).field) η T) :
    ∃ C, 0 ≤ C ∧ ∀ i, Bound a b
      (nonresIntegratedDot β (f i) (F i) (-2) 2) (C / nonresRateDot (f i)) := by
  let G (i : ι) := paramIBPAuxDot (R i) (F i) 1
  have hbox : S ⊆ basicBox a b c d := hi.trans interior_subset
  have hGs (i : ι) : ContDiff ℝ ∞ (G i) :=
    paramIBPAux_smooth_dot (hRs i) (hFs i) 1
  have hGspace (i : ι) (p : Physical) (hp : p ∉ basicBox a b c d) (g : ℝ) :
      G i (p,g) = 0 :=
    nonres_aux_spatial_zero_dot hS (hspace i) 1 p (mt (fun h => hbox h) hp) g
  have hGann (i : ι) (p : Physical) (g : ℝ) (hx : g ∉ gBand) :
      G i (p,g) = 0 := paramIBPAux_annular_zero_dot (hann i) 1 p g hx
  have hcut := nonres_uniform_paramIBP_cutoffs_dot hS hi hspace hRc hFc 1
  obtain ⟨C,hC,hB⟩ := refined_packet h hv hcut ht hg
  refine ⟨4*C,by positivity,?_⟩
  intro i
  have hslice (g : ℝ) (hh : g ∈ gBand) :
      Bound a b (nonresGKernelDot β (f i) (G i) g) C := by
    rw [nonres_g_kernel_author_dot (s:=f i) (F:=G i) (g:=g) h.panel h.band
      (hv (i,⟨g,hh⟩)) (fun p hx => hGspace i p hx g)]
    exact hB (i,⟨g,hh⟩)
  have hj := nonres_integrated_bound_dot (zero_lt_one.trans_le h.band.base) (hs i).q
    (hGs i).continuous (hGspace i) (hGann i) hC hslice
  let Z := (nonresRateDot (f i):ℂ)*Complex.I
  have hp := nonres_rate_pos_dot (hs i)
  have hz : ‖Z‖ = nonresRateDot (f i) := by
    unfold Z
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_of_nonneg hp.le]
  have hn : Z ≠ 0 := norm_pos_iff.mp (hp.trans_eq hz.symm)
  have he : nonresIntegratedDot β (f i) (F i) (-2) 2 =
      fun U W => Z⁻¹*((-1:ℂ)*nonresIntegratedDot β (f i) (G i) (-2) 2 U W) := by
    funext U W
    have hID := nonres_integrated_IBP_dot h.panel h.band hd (hs i) (hRs i) (hFs i)
      hS hbox (hspace i) (hann i) (fun p hp g hh => hRi i (p,g) ⟨hp,hh⟩) 1 U W
    simp only [pow_one] at hID
    unfold G Z
    rw [← hID,inv_mul_cancel_left₀ hn]
  have hm := (hj.const (-1)).const Z⁻¹
  rw [← he,norm_inv,hz,norm_neg,norm_one,one_mul,mul_comm _ (4*C),← div_eq_mul_inv] at hm
  exact hm

#print axioms integrated

end TinyRatio
end Flandrin.OpposingTemporal.Stationary.Low
