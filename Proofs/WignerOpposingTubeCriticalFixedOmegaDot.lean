module
public import WignerOpposingTubeActualCriticalIntegralDot
public import WignerOpposingTubeNonstatPhysicalMixedJetDot
@[expose] public section

/-! A single compact critical parameter class chosen before every
physical scale. The smooth Ω equals one on the true retained support;
it is not an additional factor of the physical angular integrand.
The compactification includes σ/q, σq, 1/q, σ/η, η, g and ν=n/μ,
including every limiting scale coordinate. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Metric
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology

def tubeCriticalParamFromJoint (x:TubeHighJointCoord) (ν:ℝ):TubeCriticalParam:=
  (fun i:Fin 6=>x (Fin.castAdd 4 i),(ν,(x 6,(x 7,x 8))))

theorem tubeCriticalParamFromJoint_raw (x:TubeHighJointCoord) (ν:ℝ) (hθ:x 9=0):
    tubeCriticalRawPoint (tubeCriticalParamFromJoint x ν) 0=x:=by
  rw [tubeCriticalRawPoint_coordinates]
  funext i
  fin_cases i <;> simp [tubeCriticalParamFromJoint,Fin.castAdd,hθ]

def tubeCriticalSignedJointSet
    (B ηmax gmin G z₀ A:ℝ) (positive:Bool):Set TubeHighJointCoord:=
  tubeHighChartCompact B ηmax gmin G z₀ A ∩
    ({x|x 9=0} ∩ (if positive then {x|gmin≤x 5} else {x|x 5≤-gmin}))

def tubeCriticalFixedCompact
    (B ηmax gmin G z₀ A νmax:ℝ) (positive:Bool):Set TubeCriticalParam:=
  (fun y:TubeHighJointCoord×ℝ=>tubeCriticalParamFromJoint y.1 y.2) ''
    (tubeCriticalSignedJointSet B ηmax gmin G z₀ A positive ×ˢ Icc 0 νmax)

theorem tubeCriticalFixedCompact_isCompact
    (B ηmax gmin G z₀ A νmax:ℝ) (positive:Bool):
    IsCompact (tubeCriticalFixedCompact B ηmax gmin G z₀ A νmax positive):=by
  have hθ:IsClosed ({x:TubeHighJointCoord|x 9=0}):=
    isClosed_eq (continuous_apply _) continuous_const
  have hsign:IsClosed (if positive then {x:TubeHighJointCoord|gmin≤x 5} else {x|x 5≤-gmin}):=by
    cases positive
    · exact isClosed_le (continuous_apply _) continuous_const
    · exact isClosed_le continuous_const (continuous_apply _)
  have hS:IsCompact (tubeCriticalSignedJointSet B ηmax gmin G z₀ A positive):=
    (tubeHighChartCompact_isCompact B ηmax gmin G z₀ A).inter_right (hθ.inter hsign)
  have hP:Continuous (fun y:TubeHighJointCoord×ℝ=>tubeCriticalParamFromJoint y.1 y.2):=by
    unfold tubeCriticalParamFromJoint
    exact (continuous_pi fun i=>(continuous_apply (Fin.castAdd 4 i)).comp continuous_fst).prodMk
      (continuous_snd.prodMk (((continuous_apply 6).comp continuous_fst).prodMk
        (((continuous_apply 7).comp continuous_fst).prodMk ((continuous_apply 8).comp continuous_fst))))
  exact (hS.prod isCompact_Icc).image hP

theorem tubeCriticalFixedCompact_subset_domain
    (e B ηmax gmin G z₀ A νmax:ℝ) (positive:Bool)
    (hη:0≤ηmax) (hgmin:0<gmin) (hG:0≤G) (hz:0<z₀) (hA:0<A)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1)
    (hνmax:νmax<gmin*A/4):
    tubeCriticalFixedCompact B ηmax gmin G z₀ A νmax positive⊆tubeCriticalDomain e positive:=by
  rintro p ⟨⟨x,ν⟩,hx,rfl⟩
  let p:=tubeCriticalParamFromJoint x ν
  have hChart:x∈tubeHighChartCompact B ηmax gmin G z₀ A:=hx.1.1
  have hθ:x 9=0:=hx.1.2.1
  have hRaw:tubeCriticalRawPoint p 0=x:=tubeCriticalParamFromJoint_raw x ν hθ
  have hOpen:x∈tubeHighChartOpen e:=
    tubeHighChartCompact_subset_open e B ηmax gmin G z₀ A
      hη hgmin hG hz hA hsmall hsmall2 hChart
  rcases hChart with ⟨_,_,_,_,_,_,hg0,_,_,hU,hV⟩
  have hg:p.1 5=x 5:=rfl
  have hSign:if positive then 0<p.1 5 else p.1 5<0:=by
    have hs:=hx.1.2.2
    cases positive
    · simp only [Bool.false_eq_true,if_false] at hs ⊢
      rw [hg]
      exact hs.trans_lt (by linarith)
    · simp only [if_true] at hs ⊢
      rw [hg]
      exact hgmin.trans_le hs
  have hLower:gmin*A≤|tubeCriticalAmpParam p|:=by
    unfold tubeCriticalAmpParam
    rw [hg,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
    change gmin*A≤|x 5| *Real.sqrt (x 7)*Real.sqrt (x 8)
    calc
      _=gmin*Real.sqrt A*Real.sqrt A:=by rw [mul_assoc,Real.mul_self_sqrt hA.le]
      _≤_:=mul_le_mul (mul_le_mul hg0 (Real.sqrt_le_sqrt hU) (Real.sqrt_nonneg _) (abs_nonneg _))
        (Real.sqrt_le_sqrt hV) (Real.sqrt_nonneg _) (by positivity)
  have hpos:0 < |tubeCriticalAmpParam p|:=(mul_pos hgmin hA).trans_le hLower
  have hRatio:|p.2.1/tubeCriticalAmpParam p|<1/4:=by
    rw [abs_div,show p.2.1=ν from rfl,abs_of_nonneg hx.2.1]
    apply (div_lt_iff₀ hpos).mpr
    linarith only [hx.2.2,hνmax,hLower]
  exact ⟨by rw [hRaw];exact hOpen,hSign,hRatio⟩

/-- Every actual retained physical parameter with the true nonzero
D/E support belongs to the fixed compact set. This is precisely
where the auxiliary compact chart cutoff must equal one. -/
theorem tubeCriticalFixedCompact_physical_mem
    {R q η g ν ηmax gmin G z₀ z₁ a b c d νmax:ℝ} (positive:Bool)
    (hR:1≤R) (hq:1≤q) (hRet:q^2≤R) (hη:0<η) (hηmax:η≤ηmax)
    (hRη:1≤R*η) (hgmin:gmin≤|g|) (hgmax:|g|≤G)
    (hgs:if positive then gmin≤g else g≤-gmin)
    (hν:ν∈Icc 0 νmax) (hz:0<z₀) (ha:0<a) (hc:0<c)
    {D E:ℝ×ℝ→ℝ} (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ)
    (hES:tsupport E⊆Icc c d×ˢ Icc a b)
    {x:TubePacketCoord} (hx:(x,0) ∈ tubeNonstatDESupport g D E):
    tubeCriticalPacketParam (tubeFixedScale (1/R) q η g) ν x∈
      tubeCriticalFixedCompact (tubeNonstatChartBound ηmax G z₁ b d) ηmax gmin G z₀ (min a c) νmax positive:=by
  let y:=tubePhysicalChartPoint (1/R) q η g x.2.1 x.2.2 x.1 0
  have hy:y∈tubeHighChartCompact (tubeNonstatChartBound ηmax G z₁ b d) ηmax gmin G z₀ (min a c):=
    tubeNonstatChartCompact (y:=(x,0)) hR hq hRet hη hηmax hRη hgmin hgmax hz ha hc hDS hES hx
      (show (0:ℝ)∈Icc 0 (2*Real.pi) from ⟨le_rfl,by positivity⟩)
  have hθ:y 9=0:=by simp [y,tubePhysicalChartPoint_eq]
  have hg:y 5=g:=by simp [y,tubePhysicalChartPoint_eq]
  refine ⟨(y,ν),⟨⟨hy,hθ,?_⟩,hν⟩,?_⟩
  · cases positive <;> simpa [hg] using hgs
  · unfold tubeCriticalParamFromJoint tubeCriticalPacketParam
    refine Prod.ext ?_ ?_
    · funext i
      fin_cases i <;> rfl
    · rfl

theorem tubeCriticalFixedOmega_exists
    (e B ηmax gmin G z₀ A νmax:ℝ) (positive:Bool)
    (hη:0≤ηmax) (hgmin:0<gmin) (hG:0≤G) (hz:0<z₀) (hA:0<A)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1)
    (hνmax:νmax<gmin*A/4)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ):
    ∃ Ω:TubeCriticalParam→ℝ,ContDiff ℝ ∞ Ω ∧ HasCompactSupport Ω ∧
      tsupport Ω⊆tubeCriticalDomain e positive ∧
      EqOn Ω (fun _=>1) (tubeCriticalFixedCompact B ηmax gmin G z₀ A νmax positive):=by
  have hK:=tubeCriticalFixedCompact_isCompact B ηmax gmin G z₀ A νmax positive
  have hKD:=tubeCriticalFixedCompact_subset_domain e B ηmax gmin G z₀ A νmax positive
    hη hgmin hG hz hA hsmall hsmall2 hνmax
  obtain ⟨Ω,hΩ,hΩC,hΩD,N,hN,hKN,hOne⟩:=
    tube_compact_neighborhood_mask hK (tubeCriticalDomain_open e positive) hKD hζ
  exact ⟨Ω,hΩ,hΩC,hΩD,hOne.mono hKN⟩

#print axioms tubeCriticalParamFromJoint_raw
#print axioms tubeCriticalFixedCompact_isCompact
#print axioms tubeCriticalFixedCompact_subset_domain
#print axioms tubeCriticalFixedCompact_physical_mem
#print axioms tubeCriticalFixedOmega_exists
end Wigner.Opposing.Tube
