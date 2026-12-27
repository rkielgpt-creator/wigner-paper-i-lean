module
public import WignerOpposingTubeHighJointChartDot
public import OpposingLowUniformPlateauDot
@[expose] public section

/-! The actual original retained high/intermediate frequency mask in
joint normalized physical coordinates. The outer time cutoff and the
central detuning cutoff are evaluated at their actual quotients.
At σ/q=0, σ/η=0 and h=1/q=0 their complements extend by the
exact plateau, not by an asymptotic estimate. The original χ(t−T0)
appears separately in highDressedScalar, exactly once. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Filter
open Flandrin.OpposingTemporal.Stationary.Low
  (LowPlateauDot plateauRatioDot plateauRatio_eq_dot plateauRatio_smooth_dot mix)
open scoped ContDiff Topology

/-- Away from the genuinely singular (0,0), the existing plateau
extension theorem covers both cases. The nonzero denominator branch
does not require the numerator to be nonzero. -/
theorem tube_plateau_ratio_smoothAt {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ)
    {p:ℝ×ℝ} (hp:p.1≠0∨p.2≠0):
    ContDiffAt ℝ ∞ (plateauRatioDot ζ) p:=by
  rcases hp with hp|hp
  · exact plateauRatio_smooth_dot hζ hp
  · have hd:ContDiffAt ℝ ∞ (fun q:ℝ×ℝ=>q.1/q.2) p:=
      contDiffAt_fst.div contDiffAt_snd hp
    apply (hζ.smooth.contDiffAt.comp p hd).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually_ne hp] with q hq
    simp [plateauRatioDot,hq]

def tubeHighDetuneUnit (e:ℝ) (x:TubeHighJointCoord):ℝ :=
  let b:=shearB e
  4*b*x 6*x 5/(highRoot b (tubeHighChartP x).2+
    Real.sqrt ((x 2)^2+b*(x 6)^2))

theorem tubeHighDetuneUnit_smooth (e:ℝ):
    ContDiffOn ℝ ∞ (tubeHighDetuneUnit e) (tubeHighChartOpen e):=by
  let b:=shearB e
  have hb:0<b:=by dsimp [b,shearB];positivity
  have hBand:MapsTo (fun x=> (tubeHighChartP x).2) (tubeHighChartOpen e) (normalizedDomain b):=
    fun x hx=>hx.2.1
  have hP:ContDiffOn ℝ ∞ (fun x=>(tubeHighChartP x).2) (tubeHighChartOpen e):=
    (contDiff_snd.comp tubeHighChartP_smooth).contDiffOn
  have hR:ContDiffOn ℝ ∞ (fun x=>highRoot b (tubeHighChartP x).2) (tubeHighChartOpen e):=
    (highRoot_smooth b).comp hP hBand
  have hS:ContDiffOn ℝ ∞ (fun x:TubeHighJointCoord=>Real.sqrt ((x 2)^2+b*(x 6)^2))
      (tubeHighChartOpen e):=by
    apply (show ContDiff ℝ ∞ (fun x:TubeHighJointCoord=>(x 2)^2+b*(x 6)^2) from by fun_prop).contDiffOn.sqrt
    intro x hx
    have hz:0<x 6:=(hBand hx).1
    positivity
  unfold tubeHighDetuneUnit
  apply ContDiffOn.div (by fun_prop) (hR.add hS)
  intro x hx
  have hR0:0<highRoot b (tubeHighChartP x).2:=
    Real.sqrt_pos.2 (hBand hx).2.2.2.1
  positivity

theorem tubeHighDetuneUnit_nonzero {e:ℝ} {x:TubeHighJointCoord}
    (hx:x∈tubeHighChartOpen e) (hg:x 5≠0):
    tubeHighDetuneUnit e x≠0:=by
  let b:=shearB e
  have hb:0<b:=by dsimp [b,shearB];positivity
  have hBand:(tubeHighChartP x).2∈normalizedDomain b:=hx.2.1
  have hz:0<x 6:=hBand.1
  have hRoot:0<highRoot b (tubeHighChartP x).2:=Real.sqrt_pos.2 hBand.2.2.2.1
  unfold tubeHighDetuneUnit
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb.ne') hz.ne') hg) ?_
  exact (show 0<highRoot b (tubeHighChartP x).2+
    Real.sqrt ((x 2)^2+b*(x 6)^2) by positivity).ne'

theorem tubeHighDetuneUnit_exact (e:ℝ) (x:TubeHighJointCoord):
    highTubeCoordinate (shearB e) (tubeHighChartP x)=
      x 4*tubeHighDetuneUnit e x:=by
  unfold highTubeCoordinate tubeHighChartP tubeHighDetuneUnit
  dsimp
  rw [←mul_div_assoc]
  congr 1
  ring

theorem tubeHighInnerPair_nonzero {e L:ℝ} (hL:0<L)
    {x:TubeHighJointCoord} (hx:x∈tubeHighChartOpen e):
    tubeHighDetuneUnit e x≠0 ∨ L*x 3≠0:=by
  by_cases hv:x 3=0
  · left
    apply tubeHighDetuneUnit_nonzero hx
    intro hg
    have hMix:tubeMixDen (tubeHighChartZ x)≠0:=hx.2.2.1
    apply hMix
    simp [tubeMixDen,tubeHighChartZ,mix,hv,hg]
  · right
    exact mul_ne_zero hL.ne' hv

def tubeHighTemporalRetained (ζ:ℝ→ℝ) (x:TubeHighJointCoord):ℝ :=
  1-plateauRatioDot ζ (x 6,x 0)
def tubeHighDetuneRetained (e L:ℝ) (ζ:ℝ→ℝ) (x:TubeHighJointCoord):ℝ :=
  1-plateauRatioDot ζ (tubeHighDetuneUnit e x,L*x 3)
def tubeHighFrequencyRetained (Q:ℝ) (ζ:ℝ→ℝ) (x:TubeHighJointCoord):ℝ :=
  1-plateauRatioDot ζ (x 6,Q*x 2)

theorem tubeHighTemporalRetained_smooth (e:ℝ) {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ):
    ContDiffOn ℝ ∞ (tubeHighTemporalRetained ζ) (tubeHighChartOpen e):=by
  intro x hx
  have hBand:(tubeHighChartP x).2∈normalizedDomain (shearB e):=hx.2.1
  have hz:0<x 6:=hBand.1
  unfold tubeHighTemporalRetained
  apply ContDiffAt.contDiffWithinAt
  exact contDiffAt_const.sub ((plateauRatio_smooth_dot hζ hz.ne').comp x (by fun_prop))

theorem tubeHighDetuneRetained_smooth (e:ℝ) {L:ℝ} (hL:0<L)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ):
    ContDiffOn ℝ ∞ (tubeHighDetuneRetained e L ζ) (tubeHighChartOpen e):=by
  intro x hx
  have hU:=tubeHighChartOpen_isOpen e
  have hD:ContDiffAt ℝ ∞ (tubeHighDetuneUnit e) x:=
    ((tubeHighDetuneUnit_smooth e) x hx).contDiffAt (hU.mem_nhds hx)
  have hM:ContDiffAt ℝ ∞ (fun y:TubeHighJointCoord=>(tubeHighDetuneUnit e y,L*y 3)) x:=
    hD.prodMk (by fun_prop)
  unfold tubeHighDetuneRetained
  exact (contDiffAt_const.sub ((tube_plateau_ratio_smoothAt hζ
    (tubeHighInnerPair_nonzero hL hx)).comp x hM)).contDiffWithinAt

theorem tubeHighFrequencyRetained_smooth (e Q:ℝ) {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ):
    ContDiffOn ℝ ∞ (tubeHighFrequencyRetained Q ζ) (tubeHighChartOpen e):=by
  intro x hx
  have hBand:(tubeHighChartP x).2∈normalizedDomain (shearB e):=hx.2.1
  have hz:0<x 6:=hBand.1
  unfold tubeHighFrequencyRetained
  exact (contDiffAt_const.sub ((plateauRatio_smooth_dot hζ hz.ne').comp x
    (by fun_prop))).contDiffWithinAt

/-- FreqMid is a fixed compact intermediate temporal cutoff.
D is the actual fixed dyadic z,g partition, E the fixed normalized
positive energy cutoff, and W the angular branch cutoff. All the
variable quotients are present in these three retained factors,
and the physical χ(t−T0) is intentionally not repeated. -/
def tubeActualHighMask (high:Bool) (e L Q:ℝ) (ζ:ℝ→ℝ)
    (FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (W:ℝ→ℝ)
    (x:TubeHighJointCoord):ℂ:=
  ((tubeHighTemporalRetained ζ x*tubeHighDetuneRetained e L ζ x*
    (if high then tubeHighFrequencyRetained Q ζ x else FreqMid (x 6))*
    D (x 6,x 5)*E (x 7,x 8)*W (x 9):ℝ):ℂ)

theorem tubeActualHighMask_smooth (high:Bool) (e Q:ℝ)
    {L:ℝ} (hL:0<L) {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ)
    {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {W:ℝ→ℝ} (hW:ContDiff ℝ ∞ W):
    ContDiffOn ℝ ∞ (tubeActualHighMask high e L Q ζ FreqMid D E W)
      (tubeHighChartOpen e):=by
  have hT:=tubeHighTemporalRetained_smooth e hζ
  have hS:=tubeHighDetuneRetained_smooth e hL hζ
  have hF:ContDiffOn ℝ ∞ (fun x:TubeHighJointCoord=>if high then tubeHighFrequencyRetained Q ζ x
      else FreqMid (x 6)) (tubeHighChartOpen e):=by
    cases high
    · simpa [Function.comp_def] using (hMid.comp (by fun_prop : ContDiff ℝ ∞ (fun x:TubeHighJointCoord=>x 6))).contDiffOn
    · simpa using tubeHighFrequencyRetained_smooth e Q hζ
  have hDE:ContDiff ℝ ∞ (fun x:TubeHighJointCoord=>D (x 6,x 5)*E (x 7,x 8)*W (x 9)):=by fun_prop
  have hR:ContDiffOn ℝ ∞ (fun x:TubeHighJointCoord=>
      tubeHighTemporalRetained ζ x*tubeHighDetuneRetained e L ζ x*
        (if high then tubeHighFrequencyRetained Q ζ x else FreqMid (x 6))*
        D (x 6,x 5)*E (x 7,x 8)*W (x 9)) (tubeHighChartOpen e):=by
    simpa only [mul_assoc] using ((hT.mul hS).mul hF).mul hDE.contDiffOn
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hR

/-- Exact normalized mask equality at the physical point. The
retained quotient d₀/(Lσ) and the τ/σ quotient are not merely replaced
by asymptotically equivalent expressions. For the intermediate
case q=1, the fixed normalized frequency cutoff is at the actual τ. -/
theorem tubeActualHighMask_exact (high:Bool) (e:ℝ)
    {L Q σ q η g z U V θ t:ℝ}
    (hL:0<L) (hQ:0<Q) (hσ:0<σ) (hq:0<q) (hη:0<η)
    (hz:0<z) (ht:0<t) (hMid:high=false→q=1)
    (hg:gamma (shearB e) (q*z) t=η*g)
    (x:TubeHighJointCoord)
    (h0:x 0=σ/q) (h1:x 1=σ*q) (h2:x 2=1/q) (h3:x 3=σ/η)
    (h4:x 4=η) (h5:x 5=g) (h6:x 6=z) (h7:x 7=U) (h8:x 8=V) (h9:x 9=θ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (W:ℝ→ℝ):
    tubeActualHighMask high e L Q ζ FreqMid D E W x=
      (((1-ζ ((q*z)/σ))*
        (1-ζ ((t-center (shearB e) (q*z))/(L*σ)))*
        (if high then 1-ζ ((q*z)/Q) else FreqMid (q*z))*
        D (z,g)*E (U,V)*W θ:ℝ):ℂ):=by
  have hP:tubeHighChartP x=((σ/q,σ*q),((1/q,gamma (shearB e) (q*z) t),z)):=by
    simp [tubeHighChartP,h0,h1,h2,h4,h5,h6,hg]
  have hd0:η*tubeHighDetuneUnit e x=t-center (shearB e) (q*z):=by
    rw [←h4,←tubeHighDetuneUnit_exact,hP]
    -- the exact tube-coordinate lemma is independent of R; instantiate R=1/σ.
    convert high_tube_coordinate_exact (e:=e) (R:=1/σ) hq hz ht using 1
    simp [hσ.ne']
  have hTime:x 6/x 0=q*z/σ:=by rw [h6,h0]; field_simp [hσ.ne',hq.ne'] <;> ring
  have hDetune:tubeHighDetuneUnit e x/(L*x 3)=
      (t-center (shearB e) (q*z))/(L*σ):=by
    rw [h3,←hd0]
    field_simp [hL.ne',hσ.ne',hη.ne'] <;> ring
  have hFreq:x 6/(Q*x 2)=q*z/Q:=by
    rw [h6,h2];field_simp [hQ.ne',hq.ne'] <;> ring
  unfold tubeActualHighMask tubeHighTemporalRetained tubeHighDetuneRetained tubeHighFrequencyRetained
  rw [plateauRatio_eq_dot ζ _ _ (by rw [h0];positivity),
    plateauRatio_eq_dot ζ _ _ (by rw [h3];positivity),hTime,hDetune]
  cases high
  · have hq1:=hMid rfl
    simp [hq1,h5,h6,h7,h8,h9]
  · simp only [if_true]
    rw [plateauRatio_eq_dot ζ _ _ (by rw [h2];positivity),hFreq,h5,h6,h7,h8,h9]

#print axioms tube_plateau_ratio_smoothAt
#print axioms tubeHighDetuneUnit_smooth
#print axioms tubeHighDetuneUnit_nonzero
#print axioms tubeHighDetuneUnit_exact
#print axioms tubeHighInnerPair_nonzero
#print axioms tubeHighTemporalRetained_smooth
#print axioms tubeHighDetuneRetained_smooth
#print axioms tubeHighFrequencyRetained_smooth
#print axioms tubeActualHighMask_smooth
#print axioms tubeActualHighMask_exact
end Wigner.Opposing.Tube
