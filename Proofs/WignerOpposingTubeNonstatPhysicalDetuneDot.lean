module
public import WignerOpposingTubeNonstatPhysicalBaseDot
@[expose] public section

/-! True signed physical detuning and full original cutoff support
for the nonstationary angular base, including the χ(t−T0) factor.
The physical time is reconstructed by the actual positive high
root and its gamma identity; no arbitrary detuning guard is
assumed on the extended amplitude. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open scoped ContDiff Topology

def tubeNonstatPhysicalTime (e q η g z:ℝ):ℝ :=
  2*q*Real.sqrt (highRad (shearB e) ((1/q,η*g),z))
def tubeNonstatPhysicalDetune (e q η g z:ℝ):ℝ :=
  tubeNonstatPhysicalTime e q η g z-center (shearB e) (q*z)

theorem tubeNonstatPhysicalDetune_continuous (e q η g:ℝ):
    Continuous (tubeNonstatPhysicalDetune e q η g):=by
  unfold tubeNonstatPhysicalDetune tubeNonstatPhysicalTime highRad center
  fun_prop

theorem tubeNonstatPhysicalDetune_exact {e σ q η g:ℝ}
    (hσ:0<σ) (hq:0<q) (hη:0<η) (hg:g≠0)
    (hsmall:2*shearB e*|η*g|≤1) (hsmall2:shearB e*(η*g)^2<1)
    {y:TubeNonstatFreeCoord×ℝ} (hy:y∈tubeNonstatPositive):
    let z:=y.1.2.1
    let t:=tubeNonstatPhysicalTime e q η g z
    0<t ∧gamma (shearB e) (q*z) t=η*g ∧
      highTubeCoordinate (shearB e)
        (tubeHighChartP (tubePhysicalChartPoint σ q η g z y.1.2.2 y.1.1 y.2))=
        tubeNonstatPhysicalDetune e q η g z:=by
  intro z t
  let b:=shearB e
  have hb:0<b:=by dsimp [b,shearB];positivity
  have hsafe:=tubeNonstatPhysicalChart_safe hσ hq hη hg hsmall hsmall2 hy
  have hz:0<z:=hy.1
  have hP:tubeHighChartP (tubePhysicalChartPoint σ q η g z y.1.2.2 y.1.1 y.2)=
    ((σ/q,σ*q),((1/q,η*g),z)):=by rw [tubePhysicalChartPoint_eq];simp [tubeHighChartP]
  have hBand:(tubeHighChartP (tubePhysicalChartPoint σ q η g z y.1.2.2 y.1.1 y.2)).2∈normalizedDomain b:=hsafe.2.1
  rw [hP] at hBand
  have hRad:0<highRad b ((1/q,η*g),z):=hBand.2.2.2.1
  have ht:0<t:=by dsimp [t,tubeNonstatPhysicalTime,b];positivity
  have ht2:t^2/4=q^2*highRad b ((1/q,η*g),z):=calc
    _=q^2*(Real.sqrt (highRad b ((1/q,η*g),z)))^2:=by dsimp [t,tubeNonstatPhysicalTime,b];ring
    _=_:=by rw [Real.sq_sqrt hRad.le]
  have hgExact:gamma b (q*z) t=η*g:=by
    unfold gamma
    rw [ht2]
    unfold highRad
    dsimp
    field_simp [hq.ne',hb.ne',hz.ne']; ring
  refine ⟨ht,hgExact,?_⟩
  rw [hP,←hgExact]
  change highTubeCoordinate b ((σ/q,σ*q),((1/q,gamma b (q*z) t),z))=t-center b (q*z)
  have h:=high_tube_coordinate_exact (e:=e) (R:=1/σ) hq hz ht
  simpa [b,hσ.ne'] using h

def tubeNonstatTrueSupport (e q η g:ℝ) (χ:ℝ→ℂ) (D E:ℝ×ℝ→ℝ):Set (TubeNonstatFreeCoord×ℝ):=
  tubeNonstatDESupport g D E ∩
  (fun y=>tubeNonstatPhysicalDetune e q η g y.1.2.1) ⁻¹' tsupport χ

theorem tubeNonstatTrueSupport_closed (e q η g:ℝ) (χ:ℝ→ℂ) (D E:ℝ×ℝ→ℝ):
    IsClosed (tubeNonstatTrueSupport e q η g χ D E):=
  (tubeNonstatDESupport_closed g D E).inter
    ((isClosed_tsupport χ).preimage ((tubeNonstatPhysicalDetune_continuous e q η g).comp (by fun_prop)))

theorem tubeNonstatBase_true_tsupport (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) {σ q η g:ℝ}
    (hσ:0<σ) (hq:0<q) (hη:0<η) (hg:g≠0)
    (hsmall:2*shearB e*|η*g|≤1) (hsmall2:shearB e*(η*g)^2<1):
    tsupport (tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g)⊆
      tubeNonstatTrueSupport e q η g χ D E:=by
  apply closure_minimal _ (tubeNonstatTrueSupport_closed e q η g χ D E)
  intro y hy
  have hDE:=tubeNonstatBase_tsupport high e L Q j χ ζ FreqMid D E σ q η g (subset_tsupport _ hy)
  have hyP:y∈tubeNonstatPositive:=by
    by_contra h
    exact hy (by simp [tubeNonstatBase,h])
  have hraw:tubeNonstatRaw high e L Q j χ ζ FreqMid D E σ q η g y≠0:=by
    simpa [Function.mem_support,tubeNonstatBase,hyP] using hy
  have hdet:highTubeCoordinate (shearB e)
    (tubeHighChartP (tubePhysicalChartPoint σ q η g y.1.2.1 y.1.2.2 y.1.1 y.2))=
    tubeNonstatPhysicalDetune e q η g y.1.2.1:=
    (tubeNonstatPhysicalDetune_exact hσ hq hη hg hsmall hsmall2 hyP).2.2
  have hχ:χ (tubeNonstatPhysicalDetune e q η g y.1.2.1)≠0:=by
    by_contra h
    apply hraw
    have hp:Fin.append (tubeFixedScale σ q η g) (tubeNonstatFreeIso y)=
        tubePhysicalChartPoint σ q η g y.1.2.1 y.1.2.2 y.1.1 y.2:=rfl
    unfold tubeNonstatRaw tubeFixedDressedAmplitude highDressedAmplitude highDressedScalar
    rw [hp,hdet,h]
    simp
  exact ⟨hDE,subset_tsupport _ hχ⟩

theorem tubeNonstatBase_periodic (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (σ q η g:ℝ)
    (x:TubeNonstatFreeCoord):
    Function.Periodic (fun θ=>tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g (x,θ))
      (2*Real.pi):=by
  intro θ
  have hP : (x,θ+2*Real.pi) ∈ tubeNonstatPositive ↔ (x,θ) ∈ tubeNonstatPositive := Iff.rfl
  by_cases h:(x,θ)∈tubeNonstatPositive
  · have h':(x,θ+2*Real.pi)∈tubeNonstatPositive:=hP.mpr h
    simp only [tubeNonstatBase,h,h']
    unfold tubeNonstatRaw tubeFixedDressedAmplitude highDressedAmplitude highDressedScalar
    have hp(w:ℝ):Fin.append (tubeFixedScale σ q η g) (tubeNonstatFreeIso (x,w))=
      tubePhysicalChartPoint σ q η g x.2.1 x.2.2 x.1 w:=rfl
    simp_rw [hp,tubePhysicalChartPoint_eq]
    simp [tubeHighChartP,tubeHighChartZ,tubeHighChartX,tubeHighChartY,
      tubeActualHighMask,tubeHighTemporalRetained,tubeHighDetuneRetained,tubeHighFrequencyRetained,
      tubeHighDetuneUnit,polarY,Real.sin_add_two_pi,Real.cos_add_two_pi]
  · have h':(x,θ+2*Real.pi)∉tubeNonstatPositive:=fun h'=>h (hP.mp h')
    simp [tubeNonstatBase,h,h']

#print axioms tubeNonstatPhysicalDetune_continuous
#print axioms tubeNonstatPhysicalDetune_exact
#print axioms tubeNonstatTrueSupport_closed
#print axioms tubeNonstatBase_true_tsupport
#print axioms tubeNonstatBase_periodic
end Wigner.Opposing.Tube
