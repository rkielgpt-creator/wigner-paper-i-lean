module
public import OpposingLowNonresonantSourceDot
public import WignerOpposingTubeLowNonresonantFlatIBPDot
public import WignerOpposingTubeLowNonresonantPhaseDot

@[expose] public section

/-! # The transformed damped amplitude is an actual temporal packet

The author already proves Control.comp, Control.dir, Cutoffs.amplitude
and Amplitude.packet. Use them on the same compact signed g panel.
The reciprocal is the genuine global smooth extension from the
nonresonant chart; its value agrees only where needed. The transformed
amplitude contains the physical damping already, so it is passed
directly to Packet/Data.first, *not* attached to a second Gaussian. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology
open Flandrin.OpposingCutoff Flandrin.OpposingByParts

variable {ι : Type} {e β a b c d r δ μ δ₀ L K0 Θ : ℝ}

def nonresPanelDot (a b c d : ℝ) : Set VPoint := basicBox a b c d ×ˢ gBand

theorem nonresPanel_compact_dot (a b c d : ℝ) : IsCompact (nonresPanelDot a b c d) := by
  have hg : IsCompact gBand :=
    isCompact_Icc.of_isClosed_subset gBand_closed (fun _ hx=>abs_le.mp hx.2)
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod hg

def nonresChartDot (s : Params) (x : VPoint) : LowNonresPoint :=
  lowNonresChartDot s.q s.eta s.rho s.theta ((x.1.2.1,x.1.2.2,x.1.1),x.2)

def nonresConstantDot (s : Params) : LowNonresPoint :=
  lowNonresPointDot s.q s.eta s.rho 0 0 0 0 s.theta

def nonresFixedPartDot (x : VPoint) : LowNonresPoint :=
  lowNonresChartLinearDot ((x.1.2.1,x.1.2.2,x.1.1),x.2)

theorem nonresChart_affine_dot (s : Params) (x : VPoint) :
    nonresChartDot s x=nonresFixedPartDot x+nonresConstantDot s :=
  lowNonresChart_affine_dot s.q s.eta s.rho s.theta _

theorem nonresFixedPart_smooth_dot : ContDiff ℝ ∞ nonresFixedPartDot := by
  unfold nonresFixedPartDot
  exact lowNonresChartLinearDot.contDiff.comp (by fun_prop)

theorem nonresChart_smooth_dot (s : Params) : ContDiff ℝ ∞ (nonresChartDot s) := by
  rw [show nonresChartDot s=fun x=>nonresFixedPartDot x+nonresConstantDot s
    from funext (nonresChart_affine_dot s)]
  exact nonresFixedPart_smooth_dot.add contDiff_const

/-- Uniform real normalization on every actual signed detuning shell.
All lower bounds are inherited from the checked literal (6.10). -/
theorem nonres_family_chart_bounds_dot (hp : Panel a b c d r)
    (hb : Band β δ μ) (hd : 2*δ₀≤δ)
    {f : ι → Params} (hv : ∀ i, Shell δ₀ L (f i))
    (hsmall : ∀ i, 4*β*(f i).q^2+8*β*(f i).q*(f i).eta≤1/2)
    (hK : 2*detuningRatioCutoff c d b≤K0)
    (hinput : ∀ i, K0*(f i).rho≤(f i).eta)
    (hband : ∀ i, (f i).eta≤(f i).q/64 ∨ 32*(f i).q≤(f i).eta)
    (hθ : ∀ i, |(f i).theta|≤Θ) (i : ι) {x : VPoint}
    (hx : x∈nonresPanelDot a b c d) :
    let p := nonresChartDot (f i) x
    ‖p‖≤lowNonresChartRadiusDot d b Θ ∧
      (1/4:ℝ)≤lowNonresRadDot β p ∧
      c/120≤|lowNonresNormalizedDerivativeDot β p| := by
  have hδ : δ₀≤1 := by linarith [hb.small]
  have hg := (hv i).within hx.2
  have hV := (hg.valid hδ).mono hd
  have hη' := (hv i).small.trans hδ
  have hc : 0<c := hp.margin.trans hp.right
  have ha : 0<a := hp.margin.trans hp.left
  exact lowNonres_actual_chart_bounds_dot hb hV hx.1.2.1
    (hv i).eta hη' (hsmall i) hc ha hx.1.2.2.1 hx.1.2.2.2
    hx.1.1.1 hx.1.1.2 (hθ i) hx.2.1 hx.2.2 hK (hinput i) (hband i)

/-- Actual inverse family, all mixed derivatives controlled on the
whole author box. The chart extension is chosen before the index. -/
theorem nonres_family_reciprocal_dot (hp : Panel a b c d r)
    (hb : Band β δ μ) (hd : 2*δ₀≤δ)
    {f : ι → Params} (hv : ∀ i, Shell δ₀ L (f i))
    (hsmall : ∀ i, 4*β*(f i).q^2+8*β*(f i).q*(f i).eta≤1/2)
    (hK : 2*detuningRatioCutoff c d b≤K0)
    (hinput : ∀ i, K0*(f i).rho≤(f i).eta)
    (hband : ∀ i, (f i).eta≤(f i).q/64 ∨ 32*(f i).q≤(f i).eta)
    (hθ : ∀ i, |(f i).theta|≤Θ) :
    ∃ R : ι → VPoint → ℂ,
      (∀ i, ContDiff ℝ ∞ (R i)) ∧
      Control (nonresPanelDot a b c d) R ∧
      ∀ i x, x∈nonresPanelDot a b c d →
        R i x*(lowNonresNormalizedDerivativeDot β (nonresChartDot (f i) x):ℂ)=1 := by
  have hc : 0<c := hp.margin.trans hp.right
  have ha : 0<a := hp.margin.trans hp.left
  let M := lowNonresChartRadiusDot d b Θ
  obtain ⟨u,hu,huEq,_⟩ := lowNonres_reciprocal_global_dot β M c a (c/120)
    hc ha (by positivity)
  let R : ι → VPoint → ℂ := fun i => u ∘ nonresChartDot (f i)
  let S := nonresPanelDot a b c d
  have hS : IsCompact S := nonresPanel_compact_dot _ _ _ _
  have hδ : δ₀≤1 := by linarith [hb.small]
  have hd0 : 0≤d := hc.le.trans hp.output
  have hb0 : 0≤b := ha.le.trans hp.input
  have hC (i : ι) : ‖nonresConstantDot (f i)‖≤M := by
    have hcut : 1≤detuningRatioCutoff c d b := by
      unfold detuningRatioCutoff
      have hh : 0≤240*(2*b+Real.sqrt (d*b))/c := by positivity
      linarith
    have hK1 : 1≤K0 := by linarith
    have hρη : (f i).rho≤(f i).eta :=
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK1 (hv i).rho.le :
        (f i).rho≤K0*(f i).rho).trans (hinput i)
    exact lowNonres_chart_norm_dot (hv i).q ((hv i).upper.trans hδ)
      (hv i).eta ((hv i).small.trans hδ) (hv i).rho.le hρη le_rfl
      (by norm_num) (by norm_num) le_rfl hd0 le_rfl hb0 (hθ i)
  have hM : 0≤M := (by norm_num : (0:ℝ)≤2).trans (le_max_left _ _)
  have hF : Control S (fun _ : ι => nonresFixedPartDot) :=
    Control.fixed ι hS nonresFixedPart_smooth_dot
  have hConst : Control S (fun i _ => nonresConstantDot (f i)) :=
    Control.const S hM hC
  have hChart : Control S (fun i => nonresChartDot (f i)) := by
    have he : (fun i => nonresChartDot (f i)) =
        fun i x => nonresFixedPartDot x+nonresConstantDot (f i) :=
      funext fun i=>funext (nonresChart_affine_dot (f i))
    rw [he]
    exact hF.add hConst
  have hBd : Control (Metric.closedBall (0:LowNonresPoint) M) (fun _ : ι => u) :=
    Control.fixed ι (isCompact_closedBall _ _) hu
  have hmaps : ∀ i, MapsTo (nonresChartDot (f i)) S (Metric.closedBall 0 M) := by
    intro i x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (nonres_family_chart_bounds_dot hp hb hd hv hsmall hK hinput hband hθ i hx).1
  refine ⟨R,fun i=>hu.comp (nonresChart_smooth_dot (f i)),hBd.comp hChart hmaps,?_⟩
  intro i x hx
  have hh := nonres_family_chart_bounds_dot hp hb hd hv hsmall hK hinput hband hθ i hx
  let p := nonresChartDot (f i) x
  have hU : c≤p 8 := by
    simpa [p,nonresChartDot,lowNonresChartDot,lowNonresPointDot] using hx.1.2.2.1
  have hW : a≤p 9 := by
    simpa [p,nonresChartDot,lowNonresChartDot,lowNonresPointDot] using hx.1.1.1
  change u p*(lowNonresNormalizedDerivativeDot β p:ℂ)=1
  rw [huEq p hh.1 hh.2.1 hU hW hh.2.2]
  unfold lowNonresReciprocalDot
  have hn : lowNonresNormalizedDerivativeDot β p≠0 := by
    intro h
    have hh' : c/120≤|lowNonresNormalizedDerivativeDot β p| := hh.2.2
    rw [h,abs_zero] at hh'
    linarith
  push_cast
  exact inv_mul_cancel₀ (by exact_mod_cast hn)

/-- Induction using the author's actual uniform Control and product
and directional derivative theorems. No scale factor is hidden in the
transformed amplitude. -/
theorem nonres_paramIBP_control_dot {S : Set VPoint} {R A : ι → VPoint → ℂ}
    (hR : Control S R) (hA : Control S A) (n : ℕ) :
    Control S (fun i=>paramIBPAuxDot (R i) (A i) n) := by
  induction n with
  | zero => exact hA
  | succ n ih => exact (product hR ih).dir (0,1)

/-- Fix g after integration by parts. The resulting Cutoffs are
already damped, with the original closed spatial support and strict
temporal input/output interiors. -/
theorem nonres_paramIBP_cutoffs_dot {R : ι → VPoint → ℂ}
    {f : ι → Params} (j : ℕ) {χ : ℝ → ℂ} {H : VAmplitude}
    (hh : ChartMask a b c d H)
    (hR : Control (nonresPanelDot a b c d) R)
    (hA : Control (nonresPanelDot a b c d)
      (fun i x=>source e j χ H (Pars (f i),x))) (n : ℕ) :
    Cutoffs a b c d (fun k : ι × ↥gBand =>
      fun z W U=>paramIBPAuxDot (R k.1)
        (fun x=>source e j χ H (Pars (f k.1),x)) n ((W,z,U),k.2)) := by
  let S := basicBox a b c d
  let J := ι × ↥gBand
  let A (i : ι) (x : VPoint) := source e j χ H (Pars (f i),x)
  let F (i : ι) := paramIBPAuxDot (R i) (A i) n
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hg : IsCompact gBand :=
    isCompact_Icc.of_isClosed_subset gBand_closed (fun _ hx=>abs_le.mp hx.2)
  have hc : Control (S ×ˢ gBand) F := nonres_paramIBP_control_dot hR hA n
  have hG := constant_compact S hg (f:=fun k : J=>(k.2:ℝ)) (fun k=>k.2.property)
  have hSlice : Control S (fun k : J => fun x=>F k.1 (x,k.2)) :=
    (hc.pre (fun k : J=>k.1)).comp
      (pair (Control.fixed J hs contDiff_id) hG) (fun k _ hx=>⟨hx,k.2.property⟩)
  refine ⟨hSlice,?_⟩
  intro k
  obtain ⟨P,hP,hPi,hPzero⟩ := hh.space
  have hAs : Function.support (A k.1)⊆P×ˢ(univ:Set ℝ) := by
    intro x hx
    refine ⟨?_,mem_univ _⟩
    by_contra hn
    exact hx (source_zero (hPzero x.1 hn x.2) e j χ)
  have hAt : tsupport (A k.1)⊆P×ˢ(univ:Set ℝ) :=
    closure_minimal hAs (hP.prod isClosed_univ)
  refine (closure_minimal ?_ hP).trans hPi
  intro x hx
  have hh' := paramIBPAux_tsupport_subset_dot (R k.1) (A k.1) n
    (subset_tsupport _ (show (x,(k.2:ℝ))∈Function.support (F k.1) from hx))
  exact (hAt hh').1

#print axioms nonresPanel_compact_dot
#print axioms nonresChart_affine_dot
#print axioms nonresFixedPart_smooth_dot
#print axioms nonresChart_smooth_dot
#print axioms nonres_family_chart_bounds_dot
#print axioms nonres_family_reciprocal_dot
#print axioms nonres_paramIBP_control_dot
#print axioms nonres_paramIBP_cutoffs_dot
end Flandrin.OpposingTemporal.Stationary.Low
