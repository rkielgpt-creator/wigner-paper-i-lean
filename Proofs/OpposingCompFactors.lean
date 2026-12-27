module
public import OpposingCompTest

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

open Filter
variable {e a b c d r δ μ ε L : ℝ}
variable {s : Params} {ι : Type} {f : ι → Params} {H : ι → VAmplitude}

def point (v : WeightArgs) (p : VPoint) : WeightPoint :=
  ((v.1,v.2.1,v.2.2.1,p.2),p.1.2.1)

/-- Reciprocal of the coefficient multiplying κ sin θ in the exact θ derivative. -/
def anti (v : WeightArgs) (p : VPoint) : ℂ :=
  -reciprocal (point v p) / (√(p.1.2.2*p.1.1):ℂ)

def factor (k : Bool) (z : WeightArgs × VPoint) :=
  if k then anti z.1 z.2 else (anti z.1 z.2)⁻¹

def changed (k : Bool) (s : Params) (H : VAmplitude) : VAmplitude :=
  fun p => H p * factor k (s.args,p)

theorem factor_regular (hp : Panel a b c d r) {v : WeightArgs} (hv : v ∈ weightSet e δ)
    {p : VPoint} (hx : p ∈ basicBox a b c d ×ˢ gBand) :
    anti v p ≠ 0 ∧ ∀ k, ContDiffAt ℝ ∞ (factor k) (v,p) := by
  have h₁ : point v p ∈ weightSet e δ ×ˢ Icc (1/2:ℝ) 2 :=
    ⟨⟨hv.1,hv.2.1,hv.2.2.1,hx.2⟩,hx.1.2.1⟩
  have hw : 0 < p.1.1 := (hp.margin.trans hp.left).trans_le hx.1.1.1
  have hu : 0 < p.1.2.2 := (hp.margin.trans hp.right).trans_le hx.1.2.2.1
  have hmix : weightMix (point v p) ≠ 0 := mix_ne hv.2.1 hv.2.2.1 hx.1.2.1 hx.2.1
  have hω : omega (point v p) ≠ 0 := frequency_ne (show 0 < p.1.2.1 by linarith [hx.1.2.1.1]) _
  have hR : reciprocal (point v p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hω) (inv_ne_zero hmix)
  have hrt : (√(p.1.2.2*p.1.1):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hn : anti v p ≠ 0 := div_ne_zero (neg_ne_zero.mpr hR) hrt
  have hq : ContDiffAt ℝ ∞ (fun z : WeightArgs × VPoint => point z.1 z.2) (v,p) := by
    unfold point; fun_prop
  have hi : ContDiffAt ℝ ∞ (fun z : WeightArgs × VPoint => (√(z.2.1.2.2*z.2.1.1):ℂ)) (v,p) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (v,p)
      ((show ContDiffAt ℝ ∞ (fun z : WeightArgs × VPoint => z.2.1.2.2*z.2.1.1) (v,p) by
        fun_prop).sqrt (mul_ne_zero hu.ne' hw.ne'))
  have h : ContDiffAt ℝ ∞ (fun z : WeightArgs × VPoint => anti z.1 z.2) (v,p) :=
    by
      unfold anti
      simp only [div_eq_mul_inv]
      exact ((reciprocal_smooth h₁).comp (g:=reciprocal) (v,p) hq).neg.mul (hi.inv hrt)
  exact ⟨hn,fun k => by cases k; exact h.inv hn; exact h⟩

theorem changed_masks (hp : Panel a b c d r) (hb : Band (shearB e) δ μ)
    (hd : 2*ε ≤ δ) (hε : ε ≤ 1/(8*shearB e)) (k : Bool)
    (hs : ∀ i, Shell ε L (f i)) (hH : UniformChartMaskDot a b c d H) :
    UniformChartMaskDot a b c d (fun i => changed k (f i) (H i)) := by
  have hv (i : ι) := (hs i).arg_mem hb hd hε
  have hg : IsCompact gBand :=
    isCompact_Icc.of_isClosed_subset gBand_closed (fun _ hx => abs_le.mp hx.2)
  have hx : IsCompact (basicBox a b c d ×ˢ gBand) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod hg
  have hctrl := sections (f:=factor k) hx (weight_compact (shearB e) δ)
    (fun z hz => (factor_regular hp hz.1 hz.2).2 k) hv
  obtain ⟨S,hS,hi,hz⟩ := hH.space
  refine ⟨?_,⟨S,hS,hi,?_⟩,?_, product hH.control hctrl⟩
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases h : p ∈ basicBox a b c d ×ˢ gBand
    · exact (hH.smooth i).contDiffAt.mul
        (((factor_regular hp (hv i) h).2 k).comp p (contDiffAt_const.prodMk contDiffAt_id))
    · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [hx.isClosed.isOpen_compl.mem_nhds h] with y hy
      change y ∉ basicBox a b c d ×ˢ gBand at hy
      apply mul_eq_zero_of_left
      by_cases hu : y.1 ∈ basicBox a b c d
      · exact hH.band i y.1 y.2 (fun hg => hy ⟨hu,hg⟩)
      exact (hH.chartMask i).outside hu y.2
  · exact fun i p hp g => mul_eq_zero_of_left (hz i p hp g) _
  · exact fun i p g hg => mul_eq_zero_of_left (hH.band i p g hg) _

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

