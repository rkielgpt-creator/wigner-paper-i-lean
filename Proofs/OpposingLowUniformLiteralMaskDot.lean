module
public import OpposingLowUniformNormalizedMaskDot

@[expose] public section

/-! Uniform families for the actual retained low shell. The literal
mask below contains the original physical cutoffs before compact
normalization. Its equality with the normalized mask is proved;
the resulting UniformChartMaskDot is a theorem, not an assumed
control for the varying factors. The tube χ remains outside this
mask and is supplied once by source/atPhysicalG. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {ι : Type} {a b c d r β δ μ δ₀ L c₀ : ℝ}

/-- Common support and uniform mixed jets before each shell index.
Individual smoothness is global, so endpoint flatness is available
for signed integrations by parts. -/
structure UniformChartMaskDot (a b c d : ℝ) (H : ι → VAmplitude) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (H i)
  space : ∃ S : Set Physical, IsClosed S ∧ S⊆interiorBox a b c d ∧
    ∀ i p, p∉S → ∀ g, H i (p,g)=0
  band : ∀ i p g, g∉gBand → H i (p,g)=0
  control : Control (basicBox a b c d ×ˢ gBand) H

theorem UniformChartMaskDot.chartMask {H : ι→VAmplitude} (h : UniformChartMaskDot a b c d H) (i : ι) :
    ChartMask a b c d (H i) := by
  obtain ⟨S,hS,hsub,hzero⟩ := h.space
  exact ⟨h.smooth i,⟨S,hS,hsub,fun p hp g=>hzero i p hp g⟩,h.band i⟩

theorem UniformChartMaskDot.fixed {H : VAmplitude} (h : ChartMask a b c d H) :
    UniformChartMaskDot a b c d (fun _ : ι=>H) := by
  obtain ⟨S,hS,hsub,hzero⟩ := h.space
  have hg : IsCompact gBand :=
    isCompact_Icc.of_isClosed_subset gBand_closed (fun _ hx=>abs_le.mp hx.2)
  have hp : IsCompact (basicBox a b c d) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  exact ⟨fun _=>h.smooth,⟨S,hS,hsub,fun _ p hp g=>hzero p hp g⟩,
    fun _=>h.band,Control.fixed ι (hp.prod hg) h.smooth⟩

def lowPhysicalDetuneDot (β : ℝ) (s : Params) (x : VPoint) : ℝ :=
  (withG s x.2).time β x.1.2.1 -
    Wigner.Opposing.Tube.center β (s.q*x.1.2.1)

/-- The exact physical retained mask: both central complements and
the relative low-detuning cutoff are present with their original
arguments. The fixed H may contain the two dyadic and compact
positive-energy panel masks; the total-energy cutoff is evaluated
at U+rho² W (before rescaling the small input). -/
def lowLiteralMaskDot (β c₀ L : ℝ) (ζ ψτ ψE : ℝ→ℝ)
    (H : VAmplitude) (s : Params) (x : VPoint) : ℂ :=
  H x * (((1-ζ (s.q*x.1.2.1/(1/s.R)))*
    (1-ζ (lowPhysicalDetuneDot β s x/(L*(1/s.R))))*
    ζ (lowPhysicalDetuneDot β s x/(c₀*(s.q*x.1.2.1))) *
    ψτ (s.q*x.1.2.1)*ψE (x.1.2.2+s.rho^2*x.1.1)):ℂ)

theorem lowCutoff_actual_domain_dot (hb : Band β δ μ) (hd : 2*δ₀≤δ)
    {s : Params} (hq : 0<s.q) (hq' : s.q≤δ₀) (he : 0<s.eta) (he' : s.eta≤δ₀)
    {x : VPoint} (hz : x.1.2.1∈Icc (1/2:ℝ) 2) (hg : x.2∈gBand) :
    lowCutoffFrequencyDot (lowCutoffParsDot L s,x)∈normalizedDomain β := by
  have hq'' : s.q≤δ := by linarith [hb.radius]
  have hγ : |s.eta*x.2|≤δ := by
    rw [abs_mul,abs_of_pos he,mul_comm]
    exact (mul_le_mul hg.2 he' he.le (by norm_num)).trans hd
  apply hb.domain
  exact ⟨disk_mem hq.le hq'' hγ,⟨(by norm_num : (1/4:ℝ)≤1/2).trans hz.1,hz.2.trans (by norm_num)⟩⟩

theorem lowCutoff_actual_detune_dot (hb : 1≤β) {s : Params} {x : VPoint}
    (hd : lowCutoffFrequencyDot (lowCutoffParsDot L s,x)∈normalizedDomain β) :
    lowPhysicalDetuneDot β s x =
      s.q*s.eta*lowCutoffADot β (lowCutoffParsDot L s,x) := by
  simpa only [lowPhysicalDetuneDot, Params.time, Params.freq, Params.detune, withG,
    lowCutoffParsDot, lowCutoffTimeDot, lowCutoffFrequencyDot, lowCutoffCenterDot]
    using lowCutoff_detuning_identity_dot (x:=(lowCutoffParsDot L s,x)) hb hd

/-- Exact change to the original physical mask for all positive
original scales on the signed chart. No cutoff is discarded. -/
theorem lowCutoff_mask_eq_dot (hb : 1≤β) (hc₀ : 0<c₀) (hL : 0<L)
    {s : Params} (hR : 0<s.R) (hq : 0<s.q) (he : 0<s.eta)
    {ζ ψτ ψE : ℝ→ℝ} {H : VAmplitude} {x : VPoint}
    (hd : lowCutoffFrequencyDot (lowCutoffParsDot L s,x)∈normalizedDomain β)
    (hz : 0<x.1.2.1) :
    lowCutoffMaskDot β c₀ ζ ψτ ψE H (lowCutoffParsDot L s,x) =
      lowLiteralMaskDot β c₀ L ζ ψτ ψE H s x := by
  let y := (lowCutoffParsDot L s,x)
  have hσ : 0<1/s.R := one_div_pos.mpr hR
  have ha : ((1/s.R)/s.q)≠0 := (div_pos hσ hq).ne'
  have hw : L*(1/s.R)/(s.q*s.eta)≠0 :=
    (div_pos (mul_pos hL hσ) (mul_pos hq he)).ne'
  have hA := lowCutoff_actual_detune_dot (L:=L) hb hd
  have h₁ : x.1.2.1/((1/s.R)/s.q)=s.q*x.1.2.1/(1/s.R) := by
    field_simp [hR.ne',hq.ne'] <;> ring
  have h₂ : lowCutoffADot β y/(L*(1/s.R)/(s.q*s.eta)) =
      lowPhysicalDetuneDot β s x/(L*(1/s.R)) := by
    rw [hA]
    change lowCutoffADot β y/(L*(1/s.R)/(s.q*s.eta))=
      s.q*s.eta*lowCutoffADot β y/(L*(1/s.R))
    field_simp [hR.ne',hq.ne',he.ne',hL.ne'] <;> ring
  have h₃ : lowCutoffRelativeDot β c₀ y =
      lowPhysicalDetuneDot β s x/(c₀*(s.q*x.1.2.1)) := by
    rw [hA]
    obtain ⟨_,_,ht,hc⟩ := lowCutoff_time_center_dot hb hd
    have hn : lowCutoffTimeDot β y+lowCutoffCenterDot β y≠0 :=
      (add_pos_of_pos_of_nonneg ht ((by norm_num : (0:ℝ)≤2).trans hc)).ne'
    unfold lowCutoffRelativeDot lowCutoffADot
    change 8*β*s.eta*x.2/(c₀*(lowCutoffTimeDot β y+lowCutoffCenterDot β y))=
      s.q*s.eta*(8*β*x.1.2.1*x.2/
        (lowCutoffTimeDot β y+lowCutoffCenterDot β y))/(c₀*(s.q*x.1.2.1))
    field_simp [hn,hc₀.ne',hq.ne',hz.ne'] <;> ring
  unfold lowCutoffMaskDot lowCutoffFactorDot lowLiteralMaskDot
  change H x*(((1-plateauRatioDot ζ (x.1.2.1,(1/s.R)/s.q))*
    (1-plateauRatioDot ζ (lowCutoffADot β y,L*(1/s.R)/(s.q*s.eta)))*
    ζ (lowCutoffRelativeDot β c₀ y)*ψτ (s.q*x.1.2.1)*
    ψE (x.1.2.2+s.rho^2*x.1.1):ℝ):ℂ)=_
  rw [plateauRatio_eq_dot ζ _ _ ha,plateauRatio_eq_dot ζ _ _ hw,h₁,h₂,h₃]
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]

/-- The original retained inner factor implies precisely the relaxed
shell guard with L replaced by L/(16β). In particular we do not
replace |d₀|>Lσ by the stronger, generally false qη≥Lσ.
Whole shells with identically zero mask require no estimate. -/
theorem lowLiteralMask_shell_guard_dot (hb : Band β δ μ) (hd : 2*δ₀≤δ)
    (hL : 16*β≤L) {ζ ψτ ψE : ℝ→ℝ} (hζ : LowPlateauDot ζ)
    {H : VAmplitude} (hh : ChartMask a b c d H)
    {s : Params} (hR : 1≤s.R) (hq : 0<s.q) (hq' : s.q≤δ₀)
    (he : 0<s.eta) (he' : s.eta≤δ₀) (hr : 0<s.rho) (hr' : s.rho≤1)
    (hg₀ : s.g∈gBand)
    (hn : ∃ x, lowLiteralMaskDot β c₀ L ζ ψτ ψE H s x≠0) :
    Shell δ₀ (L/(16*β)) s := by
  obtain ⟨x,hx⟩ := hn
  have hH : H x≠0 := by
    intro hz
    exact hx (by simp [lowLiteralMaskDot,hz])
  have hp : x.1∈basicBox a b c d := by
    by_contra hn
    exact hH (hh.outside hn _)
  have hg : x.2∈gBand := by
    by_contra hn
    exact hH (hh.band _ _ hn)
  have hdom := lowCutoff_actual_domain_dot (L:=L) (x:=x) hb hd hq hq' he he' hp.2.1 hg
  have hA := lowCutoff_A_upper_dot hb.base hdom hp.2.1 hg
  have hβ : 0<β := zero_lt_one.trans_le hb.base
  have hL0 : 0<L := (by positivity : 0<16*β).trans_le hL
  have hσ : 0<1/s.R := one_div_pos.mpr (zero_lt_one.trans_le hR)
  have hc : 1-ζ (lowPhysicalDetuneDot β s x/(L*(1/s.R)))≠0 := by
    intro hz
    exact hx (by simp only [lowLiteralMaskDot, ← sub_eq_zero.mp hz, Complex.ofReal_one,
      sub_self, mul_zero, zero_mul])
  have hinner := plateau_complement_nonzero_dot hζ (mul_pos hL0 hσ) hc
  rw [lowCutoff_actual_detune_dot hb.base hdom,abs_mul,abs_of_pos (mul_pos hq he)] at hinner
  have hu := mul_le_mul_of_nonneg_left hA (mul_pos hq he).le
  have hguard : (L/(16*β))*(1/s.R)≤s.q*s.eta := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0<16*β)).2
    nlinarith only [hinner,hu]
  exact ⟨(le_div_iff₀ (by positivity : 0<16*β)).2 (by simpa using hL),
    hR,hq,hq',he,he',hguard,hg₀,hr,hr'⟩

theorem lowCutoff_pars_mem_dot (hb : 1≤β) (hδ : δ₀≤1) (hL : 16*β≤L)
    {s : Params} (hs : Shell δ₀ (L/(16*β)) s) :
    lowCutoffParsDot L s∈lowCutoffArenaDot δ₀ (16*β) := by
  have hβ : 0<β := zero_lt_one.trans_le hb
  have hσ : 0<1/s.R := one_div_pos.mpr (zero_lt_one.trans_le hs.R)
  have hL0 : 0<L := (by positivity : 0<16*β).trans_le hL
  have hq : 1/s.R≤s.q :=
    hs.lower.trans (mul_le_of_le_one_right hs.q.le (hs.small.trans hδ))
  have hw : L*(1/s.R)/(s.q*s.eta)≤16*β := by
    have hi := hs.inner
    rw [div_mul_eq_mul_div] at hi
    have hi' := (div_le_iff₀ (by positivity : 0<16*β)).1 hi
    exact (div_le_iff₀ (mul_pos hs.q hs.eta)).2 (by nlinarith only [hi'])
  exact ⟨⟨⟨hs.q.le,hs.upper⟩,⟨hs.eta.le,hs.small⟩⟩,
    ⟨hs.rho.le,hs.rho_le⟩,⟨(div_pos hσ hs.q).le,(div_le_one hs.q).2 hq⟩,
      ⟨(div_pos (mul_pos hL0 hσ) (mul_pos hs.q hs.eta)).le,hw⟩⟩

/-- Smoothness across the edge of the compact panel follows from
the *fixed* mask vanishing in a neighbourhood of every point
outside the closed box times signed annuli. -/
theorem lowCutoff_mask_smooth_dot (hb : Band β δ μ) (hd : 2*δ₀≤δ)
    (hc₀ : 0<c₀) {ζ ψτ ψE : ℝ→ℝ} (hζ : LowPlateauDot ζ)
    (hτ : ContDiff ℝ ∞ ψτ) (hE : ContDiff ℝ ∞ ψE)
    {H : VAmplitude} (hh : ChartMask a b c d H)
    {x : LowCutoffPointDot} (hx : x.1∈lowCutoffArenaDot δ₀ (16*β)) :
    ContDiffAt ℝ ∞ (lowCutoffMaskDot β c₀ ζ ψτ ψE H) x := by
  by_cases hp : x.2∈basicBox a b c d ×ˢ gBand
  · have hdom := lowCutoff_domain_dot hb hd hx hp.1.2.1 hp.2
    have hz : 0<x.2.1.2.1 := lt_of_lt_of_le (by norm_num) hp.1.2.1.1
    have hg : x.2.2≠0 := by
      intro h0
      have hh' := hp.2.1
      rw [h0,abs_zero] at hh'
      norm_num at hh'
    have hF := lowCutoff_factor_smooth_dot hb.base hc₀ hζ hτ hE hdom hz hg
    exact (hh.smooth.contDiffAt.comp x contDiffAt_snd).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x hF)
  · have hc : IsClosed (basicBox a b c d ×ˢ gBand) :=
      (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)).prod gBand_closed
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt (hc.isOpen_compl.mem_nhds hp)] with y hy
    have hz : H y.2=0 := by
      by_cases hy' : y.2.1∈basicBox a b c d
      · exact hh.band _ _ (fun hg=>hy ⟨hy',hg⟩)
      · exact hh.outside hy' _
    simp [lowCutoffMaskDot,hz]

/-- The literal scale-varying masks have common support and uniform
all-order mixed control, as an actual consequence of their
normalized formulas. No extra smooth-control hypothesis on the
varying family is supplied by the caller. -/
theorem lowLiteralMask_uniform_dot (hb : Band β δ μ) (hd : 2*δ₀≤δ)
    (hc₀ : 0<c₀) (hL : 16*β≤L)
    {ζ ψτ ψE : ℝ→ℝ} (hζ : LowPlateauDot ζ)
    (hτ : ContDiff ℝ ∞ ψτ) (hE : ContDiff ℝ ∞ ψE)
    {H : VAmplitude} (hh : ChartMask a b c d H)
    {f : ι→Params} (hv : ∀ i, Shell δ₀ (L/(16*β)) (f i)) :
    UniformChartMaskDot a b c d (fun i=>lowLiteralMaskDot β c₀ L ζ ψτ ψE H (f i)) := by
  have hδ : δ₀≤1 := by linarith [hd,hb.small]
  have hβ : 0<β := zero_lt_one.trans_le hb.base
  have hL0 : 0<L := (by positivity : 0<16*β).trans_le hL
  have hx (i : ι) := lowCutoff_pars_mem_dot hb.base hδ hL (hv i)
  let G := lowCutoffMaskDot β c₀ ζ ψτ ψE H
  have he (i : ι) (x : VPoint) :
      G (lowCutoffParsDot L (f i),x)=lowLiteralMaskDot β c₀ L ζ ψτ ψE H (f i) x := by
    by_cases hp : x∈basicBox a b c d ×ˢ gBand
    · have hz : 0<x.1.2.1 := by linarith [hp.1.2.1.1]
      exact lowCutoff_mask_eq_dot hb.base hc₀ hL0
        (zero_lt_one.trans_le (hv i).R) (hv i).q (hv i).eta
        (lowCutoff_domain_dot hb hd (hx i) hp.1.2.1 hp.2) hz
    · have hz : H x=0 := by
        by_cases hP : x.1∈basicBox a b c d
        · exact hh.band _ _ (fun hg=>hp ⟨hP,hg⟩)
        · exact hh.outside hP _
      simp [G,lowCutoffMaskDot,lowLiteralMaskDot,hz]
  have hG (i : ι) : ContDiff ℝ ∞ (fun x=>G (lowCutoffParsDot L (f i),x)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (lowCutoff_mask_smooth_dot hb hd hc₀ hζ hτ hE hh (x:=(lowCutoffParsDot L (f i),x))
      (hx i)).comp x (contDiff_const.prodMk contDiff_id).contDiffAt
  have hcompact : IsCompact (basicBox a b c d ×ˢ gBand) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
      (isCompact_Icc.of_isClosed_subset gBand_closed (fun _ hx=>abs_le.mp hx.2))
  have hctrl := sections (f:=G) hcompact (lowCutoffArena_compact_dot δ₀ (16*β))
    (fun _ hx=>lowCutoff_mask_smooth_dot hb hd hc₀ hζ hτ hE hh hx.1) hx
  have heq : (fun i x=>G (lowCutoffParsDot L (f i),x)) =
      fun i=>lowLiteralMaskDot β c₀ L ζ ψτ ψE H (f i) := funext fun i=>funext (he i)
  rw [heq] at hctrl
  obtain ⟨P,hP,hPi,hP0⟩ := hh.space
  refine ⟨?_,⟨P,hP,hPi,?_⟩,?_,hctrl⟩
  · intro i
    rw [← funext (he i)]
    exact hG i
  · intro i p hp g
    simp [lowLiteralMaskDot,hP0 p hp g]
  · intro i p g hg
    simp [lowLiteralMaskDot,hh.band p g hg]

#print axioms UniformChartMaskDot.chartMask
#print axioms UniformChartMaskDot.fixed
#print axioms lowCutoff_actual_domain_dot
#print axioms lowCutoff_actual_detune_dot
#print axioms lowCutoff_mask_eq_dot
#print axioms lowLiteralMask_shell_guard_dot
#print axioms lowCutoff_pars_mem_dot
#print axioms lowCutoff_mask_smooth_dot
#print axioms lowLiteralMask_uniform_dot
end Flandrin.OpposingTemporal.Stationary.Low
