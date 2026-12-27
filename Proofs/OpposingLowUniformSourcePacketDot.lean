module
public import OpposingLowUniformLiteralMaskDot
public import OpposingLowNonresonantPacketDot

@[expose] public section

/-! Exact family version of full physical source control and packet
support. The nonsingular scalar/Gaussian chart is unchanged; only
the first mask factor now depends on the shell index. Multiply
actual uniform Controls rather than assuming fixed-H uniformity.
No second Gaussian is introduced. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ContDiff Interval Topology

variable {ι : Type} {e a b c d r δ μ δ₀ L : ℝ}

def nonresBaseAmplitudeDot (e : ℝ) (j : ℕ) (χ : ℝ→ℂ) (x : Coordinates) : ℂ :=
  tubeAt e χ x * weight e j (weightArg x) *
    polarGaussian (shearB e) (polarArg x)

theorem nonres_base_amplitude_smooth_dot (hp : Panel a b c d r)
    (hb : Band (shearB e) δ μ) (hd : 2*δ₀≤δ) (hs : δ₀≤1/(8*shearB e))
    (j : ℕ) {χ : ℝ→ℂ} (hχ : ContDiff ℝ ∞ χ)
    {x : Coordinates} (hu : x.1∈nonresArenaDot δ₀)
    (hx : x.2∈basicBox a b c d ×ˢ gBand) :
    ContDiffAt ℝ ∞ (nonresBaseAmplitudeDot e j χ) x := by
  obtain ⟨hw,hr⟩ := nonresArgs_dot hp hb hd hs hu hx.1 hx.2
  have ht : ContDiffAt ℝ ∞ weightArg x := by unfold weightArg; fun_prop
  have hp' : ContDiffAt ℝ ∞ polarArg x := by unfold polarArg; fun_prop
  have hU : 0<(polarArg x).2.2.2 :=
    (hp.margin.trans hp.right).trans_le hx.1.2.2.1
  have hW : 0<(polarArg x).2.1 :=
    (hp.margin.trans hp.left).trans_le hx.1.1.1
  have hf := polar_smooth (zero_lt_one.trans_le hb.base) hr hU hW
  have htime := (weight_time_smooth hb hw).1.comp x ht
  have hβ : 0<shearB e := zero_lt_one.trans_le hb.base
  have hroot : ContDiffAt ℝ ∞
      (fun y : Coordinates => 1+shearB e*(y.1.1.1.1*y.2.1.2.1)^2) x := by fun_prop
  have hpos : 0<1+shearB e*(x.1.1.1.1*x.2.1.2.1)^2 := by positivity
  have hm := hroot.sqrt hpos.ne'
  have ha : ContDiffAt ℝ ∞ (tubeAt e χ) x :=
    hχ.contDiffAt.comp x (htime.sub ((contDiffAt_const (c:=(2:ℝ))).mul hm))
  exact (ha.mul ((weight_smooth hb hw j).comp x ht)).mul (hf.comp x hp')

theorem nonres_uniform_source_control_dot (hp : Panel a b c d r)
    (hb : Band (shearB e) δ μ) (hd : 2*δ₀≤δ) (hs : δ₀≤1/(8*shearB e))
    {f : ι→Params} (hv : ∀ i, Shell δ₀ L (f i))
    (j : ℕ) {χ : ℝ→ℂ} {H : ι→VAmplitude}
    (hχ : ContDiff ℝ ∞ χ) (hh : UniformChartMaskDot a b c d H) :
    (∀ i, ContDiff ℝ ∞ (fun x : VPoint=>source e j χ (H i) (Pars (f i),x))) ∧
    Control (nonresPanelDot a b c d) (fun i x=>source e j χ (H i) (Pars (f i),x)) := by
  have ha (i : ι) := nonresPars_mem_dot hb hd hs (hv i)
  have hB := sections (S:=nonresPanelDot a b c d)
    (K:=nonresArenaDot δ₀) (nonresPanel_compact_dot _ _ _ _)
    (nonresArena_compact_dot δ₀) (f:=nonresBaseAmplitudeDot e j χ)
    (fun _ hx=>nonres_base_amplitude_smooth_dot hp hb hd hs j hχ hx.1 hx.2) ha
  have hm := product hh.control hB
  have he (i : ι) (x : VPoint) :
      H i x*nonresBaseAmplitudeDot e j χ (nonresParsDot (f i),x)=
        source e j χ (H i) (Pars (f i),x) := by
    rw [source_nonresPars_eq_dot e j χ (H i) (f i) x]
    unfold nonresBaseAmplitudeDot source
    ring
  have hEq : (fun i x=>H i x*nonresBaseAmplitudeDot e j χ (nonresParsDot (f i),x)) =
      (fun i x=>source e j χ (H i) (Pars (f i),x)) :=
    funext fun i=>funext (he i)
  rw [hEq] at hm
  refine ⟨?_,hm⟩
  intro i
  have heq : (fun x : VPoint=>source e j χ (H i) (Pars (f i),x)) =
      fun x=>source e j χ (H i) (nonresParsDot (f i),x) :=
    funext (source_nonresPars_eq_dot e j χ (H i) (f i))
  rw [heq]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (nonres_source_smooth_dot hp hb hd hs j hχ (hh.chartMask i)
    (x:=(nonresParsDot (f i),x)) (ha i)).comp x
    (contDiff_const.prodMk contDiff_id).contDiffAt

/-- Generic support step for the actual already-damped family:
each transformed packet retains the one common closed spatial
support inside the positive compact panel. -/
theorem nonres_uniform_paramIBP_cutoffs_dot {R A : ι→VPoint→ℂ}
    {P : Set Physical} (hP : IsClosed P) (hPi : P⊆interiorBox a b c d)
    (hSpace : ∀ i p, p∉P → ∀ g,A i (p,g)=0)
    (hR : Control (nonresPanelDot a b c d) R)
    (hA : Control (nonresPanelDot a b c d) A) (n : ℕ) :
    Cutoffs a b c d (fun k : ι × ↥gBand =>
      fun z W U=>paramIBPAuxDot (R k.1) (A k.1) n ((W,z,U),k.2)) := by
  let S := basicBox a b c d
  let J := ι × ↥gBand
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
  have hAs : Function.support (A k.1)⊆P×ˢ(univ:Set ℝ) := by
    intro x hx
    refine ⟨?_,mem_univ _⟩
    by_contra hn
    exact hx (hSpace k.1 x.1 hn x.2)
  have hAt : tsupport (A k.1)⊆P×ˢ(univ:Set ℝ) :=
    closure_minimal hAs (hP.prod isClosed_univ)
  refine (closure_minimal ?_ hP).trans hPi
  intro x hx
  have hh' := paramIBPAux_tsupport_subset_dot (R k.1) (A k.1) n
    (subset_tsupport _ (show (x,(k.2:ℝ))∈Function.support (F k.1) from hx))
  exact (hAt hh').1

#print axioms nonres_base_amplitude_smooth_dot
#print axioms nonres_uniform_source_control_dot
#print axioms nonres_uniform_paramIBP_cutoffs_dot
end Flandrin.OpposingTemporal.Stationary.Low
