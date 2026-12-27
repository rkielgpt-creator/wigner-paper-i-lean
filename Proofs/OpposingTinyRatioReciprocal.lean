module
public import OpposingTinyRatioNorm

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


variable {ι : Type} {β a b c d r K ε L Θ : ℝ} {f : ι → Params}

theorem family_inverse (hp : Panel a b c d r) (hb : 1 ≤ β) (hε : ε ≤ 1/(40*β))
    (hK : 0 ≤ K) (hs : ∀ i, Shell ε L (f i))
    (hsmall : ∀ i, cutoff K b c d*(f i).rho ≤ (f i).q ∧ (f i).eta ≤ K*(f i).rho)
    (hθ : ∀ i, |(f i).theta| ≤ 2*π) :
    ∃ R : ι → VPoint → ℂ, (∀ i, ContDiff ℝ ∞ (R i)) ∧
      Control (nonresPanelDot a b c d) R ∧
      ∀ i x, x ∈ nonresPanelDot a b c d →
        R i x*(lowNonresNormalizedDerivativeDot β (nonresChartDot (f i) x):ℂ) = 1 := by
  have hc : 0 < c := hp.margin.trans hp.right
  have ha : 0 < a := hp.margin.trans hp.left
  have hd := hc.le.trans hp.output
  have hbb := ha.le.trans hp.input
  let M := 2+d+b+2*π
  have hβ := zero_lt_one.trans_le hb
  have hδ : ε ≤ 1 := hε.trans ((div_le_one (by positivity)).mpr (by linarith))
  have hm (i : ι) (z g U W : ℝ) (hz : z ∈ Icc (0:ℝ) 2) (hg : |g| ≤ 2)
      (hu : U ∈ Icc (0:ℝ) d) (hw : W ∈ Icc (0:ℝ) b) :
      ‖lowNonresPointDot (f i).q (f i).eta (f i).rho z g U W (f i).theta‖ ≤ M := by
    obtain ⟨hr,he,_⟩ := small_scales hK hc (hs i).rho (hsmall i).2 (hsmall i).1
    exact normalized_size (hs i).q ((hs i).upper.trans hδ) (hs i).eta
      (by linarith [(hs i).q]) (hs i).rho hr hz hg hu hw (hθ i)
  obtain ⟨u,hu,heq,_⟩ := lowNonres_reciprocal_global_dot β M c a (c/120) hc ha (by positivity)
  let S := nonresPanelDot a b c d
  have hS : IsCompact S := nonresPanel_compact_dot _ _ _ _
  have hC (i : ι) : ‖nonresConstantDot (f i)‖ ≤ M :=
    hm i 0 0 0 0 ⟨le_rfl,by norm_num⟩ (by norm_num) ⟨le_rfl,hd⟩ ⟨le_rfl,hbb⟩
  have hChart : Control S (fun i => nonresChartDot (f i)) := by
    have he : (fun i => nonresChartDot (f i)) =
        fun i x => nonresFixedPartDot x+nonresConstantDot (f i) :=
      funext fun i => funext (nonresChart_affine_dot (f i))
    rw [he]
    exact (Control.fixed ι hS nonresFixedPart_smooth_dot).add
      (Control.const S (by unfold M; positivity) hC)
  have hmaps : ∀ i, MapsTo (nonresChartDot (f i)) S (Metric.closedBall 0 M) := by
    intro i x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hm i _ _ _ _ ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans hx.1.2.1.1,hx.1.2.1.2⟩ hx.2.2
      ⟨hc.le.trans hx.1.2.2.1,hx.1.2.2.2⟩ ⟨ha.le.trans hx.1.1.1,hx.1.1.2⟩
  refine ⟨fun i => u ∘ nonresChartDot (f i),fun i => hu.comp (nonresChart_smooth_dot (f i)),
    (Control.fixed ι (isCompact_closedBall _ _) hu).comp hChart hmaps,?_⟩
  intro i x hx
  have hn := Metric.mem_closedBall.mp (hmaps i hx)
  rw [dist_zero_right] at hn
  have hh := gap hb (hs i).q (hs i).eta (hs i).rho hK (hsmall i).1 (hsmall i).2
    hx.1.2.1 hx.2.2 hc hx.1.2.2 ⟨ha.le.trans hx.1.1.1,hx.1.1.2⟩ (rad hb hε (hs i)) (f i).theta
  have hne := abs_pos.mp (lt_of_lt_of_le (by positivity : 0 < c/120) hh.2)
  dsimp only [Function.comp_apply]
  rw [heq _ hn hh.1 hx.1.2.2.1 hx.1.1.1 hh.2]
  unfold lowNonresReciprocalDot
  rw [← Complex.ofReal_mul,Complex.ofReal_eq_one]
  exact inv_mul_cancel₀ hne

#print axioms family_inverse

end TinyRatio
end Flandrin.OpposingTemporal.Stationary.Low
