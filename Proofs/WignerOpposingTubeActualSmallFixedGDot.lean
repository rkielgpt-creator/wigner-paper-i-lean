module
public import WignerOpposingTubeEqualEnergyTemporalKernelSumDot
public import WignerOpposingTubeTemporalThreeKernelSumDot
public import WignerOpposingTubeFixedGRadialScalarAdapterDot
@[expose] public section

/-! The actual small angular regime at one fixed integer harmonic:
the three original temporal operators have the genuine uniform
critical, critical and nonstationary bounds, and their exact kernel
sum is controlled by the usual L² triangle inequality. Both signs
of g use one constant fixed before all physical scales. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open Flandrin.OpposingTemporal.Stationary Flandrin.OpposingTemporal.Stationary.Local
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Interval Topology
attribute [local instance] Measure.Subtype.measureSpace

def tubeEqualEnergySmallDecay (q μ:ℝ):ℝ:=
  (Real.sqrt μ)⁻¹+(q^2/μ)^2

theorem tube_actual_small_fixedg_geometry_first
    {e a b c d z₀ z₁ r ηmax gmin G νmax rmax ε:ℝ}
    (hr:0<r) (hza:0<z₀-r) (haa:0<a-r) (hca:0<c-r)
    (hηmax:0≤ηmax) (hgmin:0<gmin) (hG:0≤G)
    (hab:a≤b) (hcd:c≤d) (hz:z₀≤z₁)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1)
    (hνchart:νmax<gmin*min a c/4)
    (hνfield:νmax≤gmin*Real.sqrt (c-r)*Real.sqrt (a-r)/4)
    (hε:0<ε) (hνmax:νmax<gmin*ε/4)
    (hεa:2*ε≤a) (hεc:2*ε≤c) (hrmax:rmax*(G*Real.sqrt d*Real.sqrt b)≤1/2):
    ∃ hmax:ℝ,0<hmax ∧ hmax≤1 ∧
      ∀ (high:Bool) (Q:ℝ) (j:ℕ)
        {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
        (hχS:tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
        {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
        {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
        (hz2:high=true→z₁≤2)
        (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ) (hES:tsupport E⊆Ioo c d×ˢ Ioo a b),
      ∃ J:ℝ,0≤J ∧∀ i:TubeNonstatPhysicalIndex high false ηmax gmin G νmax rmax,
        i.q*i.η≤hmax→∀ f:energy a b,
        let F:=applyKernel (tubeEqualEnergyFullRawKernel high e L Q j χ ζ FreqMid D E z₀ z₁
          i.R i.q i.η i.g i.n) f
        MemLp F 2 ∧ ltwo F≤J*Real.sqrt i.q*tubeEqualEnergySmallDecay i.q (tubeNonstatMu i)*‖f‖:=by
  obtain ⟨hmax,hhmax,hhmax1,hCrit⟩:=tube_actual_critical_temporal_bounds (e:=e)
    hr hza haa hca hηmax hgmin hG hab hcd hz hsmall hsmall2 hνchart hνfield
  refine ⟨hmax,hhmax,hhmax1,?_⟩
  intro high Q j L hL χ hχ hχS ζ hζ FreqMid hMid D E hD hE hz2 hDS hES
  have hEach:=fun positive flip=>hCrit high Q j positive flip hL hχ hχS hζ hMid hD hE hz2 hDS hES
  choose CK CJ hCK hCJ hCB using hEach
  obtain ⟨Kr,Jr,hKr,hJr,hRB⟩:=tube_actual_nonstat_temporal_bounds high false e Q ε j hL hχ hχS hζ hMid hD hE
    (show 0<shearB e by unfold shearB;positivity) hr hza haa hca hηmax hgmin hG
    hab hcd hz hDS hES hz2 hsmall hsmall2 hε hνmax hεa hεc hrmax
  let Jall:=CJ false false+CJ false true+CJ true false+CJ true true+Jr
  have hJall:0≤Jall:=by
    unfold Jall
    linarith only [hCJ false false,hCJ false true,hCJ true false,hCJ true true,hJr]
  refine ⟨Jall,hJall,?_⟩
  intro i hscale f
  let pos:Bool:=if 0 ≤ i.g then true else false
  have hSign:if pos then gmin ≤ i.g else i.g≤-gmin:=by
    unfold pos
    split
    · simpa [abs_of_nonneg ‹0 ≤ i.g›] using i.hgmin
    · have hneg:i.g≤0:=le_of_not_ge ‹¬0 ≤ i.g›
      have h:=i.hgmin
      rw [abs_of_nonpos hneg] at h
      simp only [Bool.false_eq_true,if_false]
      linarith
  let i0:=tubeCriticalIndexOfSmall i hgmin hG hscale false
  let iπ:=tubeCriticalIndexOfSmall i hgmin hG hscale true
  let K0:=tubeCriticalRawTemporalKernel high e L Q j χ ζ FreqMid D E z₀ z₁ i0
  let Kπ:=tubeCriticalRawTemporalKernel high e L Q j χ ζ FreqMid D E z₀ z₁ iπ
  let KR:=tubeNonstatRawTemporalKernel high false e L Q j χ ζ FreqMid D E z₀ z₁ i
  let K:=tubeEqualEnergyFullRawKernel high e L Q j χ ζ FreqMid D E z₀ z₁ i.R i.q i.η i.g i.n
  let μ:=tubeNonstatMu i
  have hμ:0<μ:=lt_of_lt_of_le (sq_pos_of_pos (zero_lt_one.trans_le i.hq)) (tubeNonstatMu_ge_square i)
  have habs:gmin≤|i.g|:=i.hgmin
  have hg:i.g≠0:=abs_pos.mp (hgmin.trans_le habs)
  have hb:0<shearB e:=by unfold shearB;positivity
  have hγb:=tubeNonstatTemporalDetuning_bound hG i
  have hs1:2*shearB e*|i.η*i.g|≤1:=
    (mul_le_mul_of_nonneg_left hγb (by positivity)).trans hsmall
  have hs2:shearB e*(i.η*i.g)^2<1:=by
    have hs:(i.η*i.g)^2≤(ηmax*G)^2:=by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hγb 2
    exact (mul_le_mul_of_nonneg_left hs hb.le).trans_lt hsmall2
  have hESclosed:tsupport E⊆Icc c d×ˢ Icc a b:=hES.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have ha:0<a:=by linarith
  have hc:0<c:=by linarith
  have hz₀:0<z₀:=by linarith
  have hR0:0 < i.R:=zero_lt_one.trans_le i.hR
  have hBase:Continuous (tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g):=
    (tubeNonstatBase_smooth high e Q j hL hχ hζ hMid hD hE hz₀ ha hc hDS hESclosed
      (show 0<1/i.R by positivity) (zero_lt_one.trans_le i.hq) i.hη hg hs1 hs2).continuous
  obtain ⟨hα,hγ⟩:=tube_equal_energy_coefficients_continuousOn hb (mul_nonneg hηmax hG) hsmall2
    i.hq hγb hz hr hza
  have hC0(t:ℝ):ContinuousOn (K0 t) (Icc a b):=
    (continuousOn_iff_continuous_domRestrict).mpr
      (tube_actual_critical_kernel_continuous_input high e L Q j χ ζ FreqMid D E i0
        ha hc hg hz hESclosed hα hγ hBase t)
  have hCπ(t:ℝ):ContinuousOn (Kπ t) (Icc a b):=
    (continuousOn_iff_continuous_domRestrict).mpr
      (tube_actual_critical_kernel_continuous_input high e L Q j χ ζ FreqMid D E iπ
        ha hc hg hz hESclosed hα hγ hBase t)
  have hCR(t:ℝ):ContinuousOn (KR t) (Icc a b):=
    (continuousOn_iff_continuous_domRestrict).mpr
      (tube_actual_nonstat_kernel_continuous_input high false e L Q j χ ζ FreqMid D E i
        ha hc hg hz hESclosed hα hγ hBase t)
  have h0:=hCB pos false i0 rfl i.hηmax i.hRη i.hq1 hSign f
  have hπ:=hCB pos true iπ rfl i.hηmax i.hRη i.hq1 hSign f
  have hR:=hRB i f
  have hEq:applyKernel K f=applyKernel (fun t w=>K0 t w+Kπ t w+KR t w) f:=by
    funext t
    unfold applyKernel
    apply integral_congr_ae
    exact ae_of_all _ (fun w=>by dsimp only; rw [show K t w=K0 t w+Kπ t w+KR t w from
      tube_equal_energy_small_kernel_exact high e L Q j χ ζ FreqMid D E i hgmin hG
        hscale ha hc hνchart hz hESclosed hα hγ hBase t w])
  have hS:=tube_temporal_applyKernel_three_add_bound_dot K0 Kπ KR hC0 hCπ hCR f
    h0.1 hπ.1 hR.1 h0.2.2 hπ.2.2 hR.2.2
  change MemLp (applyKernel K f) 2 ∧ _
  rw [hEq]
  refine ⟨hS.1,?_⟩
  have hJc:CJ pos false+CJ pos true≤Jall:=by
    cases hp:pos
    · dsimp [Jall]
      linarith only [hCJ true false,hCJ true true,hJr]
    · dsimp [Jall]
      linarith only [hCJ false false,hCJ false true,hJr]
  have hJr':Jr≤Jall:=by
    dsimp [Jall]
    linarith only [hCJ false false,hCJ false true,hCJ true false,hCJ true true]
  calc
    _≤CJ pos false*Real.sqrt i.q*(Real.sqrt μ)⁻¹*‖f‖+
        CJ pos true*Real.sqrt i.q*(Real.sqrt μ)⁻¹*‖f‖+
        Jr*Real.sqrt i.q*(i.q^2/μ)^2*‖f‖:=hS.2
    _=(CJ pos false+CJ pos true)*(Real.sqrt i.q*(Real.sqrt μ)⁻¹*‖f‖)+
        Jr*(Real.sqrt i.q*(i.q^2/μ)^2*‖f‖):=by ring
    _≤Jall*(Real.sqrt i.q*(Real.sqrt μ)⁻¹*‖f‖)+
        Jall*(Real.sqrt i.q*(i.q^2/μ)^2*‖f‖):=
      add_le_add (mul_le_mul_of_nonneg_right hJc (by positivity))
        (mul_le_mul_of_nonneg_right hJr' (by positivity))
    _=_:=by unfold tubeEqualEnergySmallDecay;ring

#print axioms tube_actual_small_fixedg_geometry_first
end Wigner.Opposing.Tube
