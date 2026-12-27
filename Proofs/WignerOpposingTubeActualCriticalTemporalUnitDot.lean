module
public import WignerOpposingTubeActualCriticalIntegralDot
public import WignerOpposingTubeTemporalTimeDataDot
public import WignerOpposingTubeTemporalSmallFieldDot
@[expose] public section

/-! Actual fixed-collar temporal Lemma 6.2 unit-family estimate
for the angular critical packets. Choose threshold from TimeData
first, then a small qη, relative to the signed angular annulus
and all positive energy collars. The exact phase is h ψ*, h=qη,
and λ=Rq, hence λh=Rq²η. Intermediate q=1 is included. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open Flandrin.OpposingTemporal.Stationary
open Flandrin.OpposingTemporal.Stationary.Local

structure TubeCriticalTemporalIndex (δ g₀ G νmax hmax:ℝ) where
  R:ℝ
  q:ℝ
  η:ℝ
  g:ℝ
  n:ℕ
  flip:Bool
  hR:1≤R
  hq:1≤q
  hη:0<η
  hRet:q^2≤R
  hγ:|η*g|≤δ
  hg:g∈tubeAngularSignedBand g₀ G
  hν:(n:ℝ)/(R*q^2*η)∈Icc (0:ℝ) νmax
  hsmall:q*η≤hmax

def tubeCriticalTemporalNu {δ g₀ G νmax hmax:ℝ}
    (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax):ℝ:=
  (i.n:ℝ)/(i.R*i.q^2*i.η)
def tubeCriticalTemporalTimeIndex {δ g₀ G νmax hmax:ℝ}
    (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax):TubeTemporalParam δ:=
  tubeTemporalBandIndex i.hq i.hγ

def tubeCriticalTemporalAlpha (b:ℝ) {δ g₀ G νmax hmax:ℝ}
    (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax) (z:ℝ):ℝ:=
  highA b ((1/i.q,i.η*i.g),z)
def tubeCriticalTemporalGamma (b:ℝ) {δ g₀ G νmax hmax:ℝ}
    (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax) (z:ℝ):ℝ:=
  highC b ((1/i.q,i.η*i.g),z)
def tubeCriticalTemporalField {δ g₀ G νmax hmax:ℝ}
    (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax) (t w:ℝ):ℝ:=
  tubeTemporalCriticalPhase i.flip i.g (tubeCriticalTemporalNu i) (i.q*i.η) t w

theorem tubeCriticalTemporalScale_exact {δ g₀ G νmax hmax:ℝ}
    (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax):
    (i.R*i.q)*(i.q*i.η)=i.R*i.q^2*i.η:=by ring

/-- The exact author estimate for all actual signed critical angular
packets, jointly in R,q,η,g,n and the branch. This is application of
the physical TimeData and true SmallField, not an abstract assumption
of those estimates. -/
theorem tube_actual_critical_temporal_unit
    {b δ g₀ G νmax a bI c d z₀ z₁ r:ℝ}
    (hb:0<b) (hδ:0≤δ) (hγsmall:b*δ^2<1)
    (hab:a≤bI) (hcd:c≤d) (hz:z₀≤z₁) (hr:0<r) (hl:0<z₀-r)
    (ha:0<a-r) (hc:0<c-r) (hg₀:0<g₀)
    (hνmax:νmax≤g₀*Real.sqrt (c-r)*Real.sqrt (a-r)/4):
    ∃ hmax:ℝ,0<hmax ∧ hmax≤1 ∧∀ C:ℝ,∃ K J:ℝ,
      ∀ i:TubeCriticalTemporalIndex δ g₀ G νmax hmax,∀ H:ℝ→ℝ→ℝ→ℂ,
      Packet a bI c d z₀ z₁ C (i.R*i.q) i.q 1 H →
      estimates a bI z₀ z₁ (i.R*i.q) i.q 1 K J
        (temporalPhase (tubeCriticalTemporalAlpha b i) (tubeCriticalTemporalGamma b i)
          (tubeCriticalTemporalField i) 1) H:=by
  obtain ⟨m,A,s,hTD,hCurve⟩:=tube_temporal_unit_timeData_dot hb hδ hγsmall hab hcd hz hr hl
  obtain ⟨ε,hε,hUnit⟩:=unit s (by linarith [s.one] : 0≤A+1)
  obtain ⟨hmax,hhmax,hhmax1,hField⟩:=tube_temporal_critical_smallField_dot
    (b:=bI) (d:=d) (G:=G) ha hc hg₀ hνmax hε
  let ι:=TubeCriticalTemporalIndex δ g₀ G νmax hmax
  let κ:ι→TubeTemporalParam δ:=tubeCriticalTemporalTimeIndex
  have hα:(tubeTemporalA b∘κ)=tubeCriticalTemporalAlpha b:=by
    funext i z
    rfl
  have hγ:(tubeTemporalC b∘κ)=tubeCriticalTemporalGamma b:=by
    funext i z
    rfl
  have hT:TimeData s (fun _ :ι=>1) (tubeCriticalTemporalAlpha b) (tubeCriticalTemporalGamma b):=by
    have h:=tube_temporal_TimeData_pre_dot hTD κ
    rw [hα,hγ] at h
    exact h
  have hC:Curve z₀ z₁ r (fun _ :ι=>1) (tubeCriticalTemporalAlpha b) (A+1):=by
    have h:=tube_temporal_Curve_pre_dot hCurve κ
    rw [hα] at h
    exact h
  have hSF:SmallField a bI c d r (tubeCriticalTemporalField (δ:=δ) (g₀:=g₀) (G:=G)
      (νmax:=νmax) (hmax:=hmax)) ε:=
    hField ι (fun i=>i.flip) (fun i=>i.g) (fun i=>tubeCriticalTemporalNu i) (fun i=>i.q*i.η)
      (fun i=>i.hg) (fun i=>i.hν) (fun i=>⟨mul_nonneg (zero_le_one.trans i.hq) i.hη.le,i.hsmall⟩)
  refine ⟨hmax,hhmax,hhmax1,?_⟩
  intro C
  obtain ⟨K,J,hEst⟩:=hUnit ι (tubeCriticalTemporalAlpha b) (tubeCriticalTemporalGamma b)
    tubeCriticalTemporalField hT hC hSF C
  exact ⟨K,J,fun i H hP=>hEst i i.q (i.R*i.q) H hP⟩

#print axioms tubeCriticalTemporalScale_exact
#print axioms tube_actual_critical_temporal_unit
end Wigner.Opposing.Tube
