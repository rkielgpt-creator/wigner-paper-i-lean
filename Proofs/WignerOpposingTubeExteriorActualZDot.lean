module
public import WignerOpposingTubeExteriorGaussianDot
public import WignerOpposingTubeActualSignedBandScalarDot

@[expose] public section

/-! Restore the actual unbounded-energy base, rather than the compact
retained energy panel. The energy cutoff is independent of time; the
literal Gaussian weights carry the full unbounded U,V dependence. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Real Filter MeasureTheory
open scoped ContDiff Interval Topology
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)

attribute [local instance] Measure.Subtype.measureSpace

def tubeExteriorZBaseDot (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    (R q η g U V θ:ℝ) (z:ℝ):ℂ:=
  tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g ((V,(z,U)),θ)

def tubeExteriorZDirDot : TubeHighJointCoord:=
  ![0,0,0,0,0,0,1,0,0,0]

theorem tube_exterior_z_dir_norm_dot:‖tubeExteriorZDirDot‖=1:=by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    fin_cases i <;> norm_num [tubeExteriorZDirDot]
  · simpa [tubeExteriorZDirDot] using norm_le_pi_norm tubeExteriorZDirDot (6:Fin 10)

theorem tube_exterior_scalar_point_line_dot (R q η g z:ℝ):
    tubeExteriorScalarPointDot R q η g z=
      tubeExteriorScalarPointDot R q η g 0+z•tubeExteriorZDirDot:=by
  unfold tubeExteriorScalarPointDot
  simp_rw [tubePhysicalChartPoint_eq]
  funext i
  fin_cases i <;> simp [tubeExteriorZDirDot]

theorem tube_exterior_polar_energy_dot {q U V θ:ℝ}
    (hq:1≤q) (hU:0≤U) (hV:0≤V):
    2*(U+V)≤highEnergy q (polarX (Real.sqrt U)) (polarY (Real.sqrt V) θ):=by
  have hX:squareNorm (polarX (Real.sqrt U))=U:=by
    simp [squareNorm,polarX,Fin.sum_univ_four,Real.sq_sqrt hU]
  have hY:squareNorm (polarY (Real.sqrt V) θ)=V:=by
    simp only [squareNorm,polarY,Fin.sum_univ_four]
    norm_num
    simp only [mul_pow,Real.sq_sqrt hV]
    nlinarith only [congrArg (fun r:ℝ=>V*r) (Real.cos_sq_add_sin_sq θ)]
  simpa only [hX,hY] using highEnergy_dominates hq (polarX (Real.sqrt U)) (polarY (Real.sqrt V) θ)

/-- Exact factorization on every positive-energy point. The dummy
scalar coordinates U=V=1, θ=0 affect no scalar factor. -/
theorem tube_exterior_base_frozen_eq_dot (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    (R q η g:ℝ) {z U V:ℝ} (θ:ℝ) (hz:0<z) (hU:0<U) (hV:0<V):
    tubeExteriorZBaseDot high e L Q j χ ζ FreqMid D E R q η g U V θ z=
      E (U,V) • tubeExteriorFrozenAmpDot high e L Q j χ ζ FreqMid D q
        (polarX (Real.sqrt U)) (polarY (Real.sqrt V) θ)
        (tubeExteriorScalarPointDot R q η g z):=by
  have hp:((V,(z,U)),θ)∈tubeNonstatPositive:=⟨hz,hU,hV⟩
  unfold tubeExteriorZBaseDot tubeNonstatBase
  rw [ite_eq_left hp]
  have hpoint:Fin.append (tubeFixedScale (1/R) q η g)
      (tubeNonstatFreeIso ((V,(z,U)),θ))=
        tubePhysicalChartPoint (1/R) q η g z U V θ:=rfl
  unfold tubeNonstatRaw tubeFixedDressedAmplitude highDressedAmplitude highDressedScalar
  rw [hpoint]
  unfold tubeExteriorFrozenAmpDot tubeExteriorFrozenScalarDot tubeExteriorFrozenGaussianDot
    highDressedScalar tubeExteriorScalarPointDot
  simp_rw [tubePhysicalChartPoint_eq]
  cases high <;> simp [tubeHighChartP,tubeHighChartZ,tubeHighChartX,tubeHighChartY,tubeActualHighMask,
    tubeHighTemporalRetained,tubeHighDetuneRetained,tubeHighFrequencyRetained,
    tubeHighDetuneUnit,Complex.real_smul]
  <;> ring

theorem tube_exterior_base_z_smoothAt_dot (high:Bool) (e Q:ℝ) (j:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ) {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ)
    {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {R q η g z U V:ℝ} (θ:ℝ) (hR:0<R) (hq:0<q) (hη:0<η) (hg:g≠0)
    (hsmall:2*shearB e*|η*g|≤1) (hsmall2:shearB e*(η*g)^2<1)
    (hz:0<z) (hU:0<U) (hV:0<V):
    ContDiffAt ℝ ∞ (tubeExteriorZBaseDot high e L Q j χ ζ FreqMid D E R q η g U V θ) z:=by
  let y:TubeNonstatFreeCoord×ℝ:=((V,(z,U)),θ)
  have hy:y∈tubeNonstatPositive:=⟨hz,hU,hV⟩
  have hraw:=tubeNonstatRaw_smoothAt high e Q j hL hχ hζ hMid hD hE
    (show 0<1/R by positivity) hq hη hg hsmall hsmall2 hy
  have he:tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g=ᶠ[𝓝 y]
      tubeNonstatRaw high e L Q j χ ζ FreqMid D E (1/R) q η g:=by
    filter_upwards [tubeNonstatPositive_open.mem_nhds hy] with x hx
    simp [tubeNonstatBase,hx]
  have hbase:=hraw.congr_of_eventuallyEq he
  exact hbase.comp z (show ContDiffAt ℝ ∞ (fun w:ℝ=>((V,(w,U)),θ)) z by fun_prop)

theorem tube_exterior_base_z_eventually_zero_dot (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    (R q η g z U V θ:ℝ)
    (h:((V,(z,U)),θ)∉tsupport (tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g)):
    tubeExteriorZBaseDot high e L Q j χ ζ FreqMid D E R q η g U V θ=ᶠ[𝓝 z] 0:=by
  have he:=notMem_tsupport_iff_eventuallyEq.mp h
  have ht:Tendsto (fun w:ℝ=>((V,(w,U)),θ)) (𝓝 z) (𝓝 ((V,(z,U)),θ)):=
    (show ContinuousAt (fun w:ℝ=>((V,(w,U)),θ)) z by fun_prop).tendsto
  exact he.comp_tendsto ht

/-- The literal base has common first two pure-time derivatives on
ALL positive energies, decaying in U+V. No retained compact-energy
support assumption appears. -/
theorem tube_exterior_actual_z_jets_dot (high:Bool) (e Q:ℝ) (j:ℕ)
    {ηmax gmin G z₀ z₁:ℝ} (hηmax:0≤ηmax) (hgmin:0<gmin) (hG:0≤G)
    (hz₀:0<z₀) (hz:z₀≤z₁)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    (hχS:tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E) (hE1:∀ p,|E p|≤1):
    ∃ C c:ℝ,0<C ∧0<c ∧∀ {R q η g:ℝ},1≤R→1≤q→q^2≤R→1≤R*η→
      0<η→η≤ηmax→gmin≤|g|→|g|≤G→
      ∀ {U V:ℝ},0<U→0<V→∀ θ:ℝ,∀ z∈Icc z₀ z₁,
      let H:=tubeExteriorZBaseDot high e L Q j χ ζ FreqMid D E R q η g U V θ
      ContDiffAt ℝ ∞ H z ∧∀ k:ℕ,k≤2→
        ‖iteratedDeriv k H z‖≤C*Real.exp (-c*(U+V)):=by
  let b:=shearB e
  let B:=1+ηmax+G+z₁
  let c:=1/tubeExteriorDampingConstant b z₁
  have hc:0<c:=by dsimp [c,tubeExteriorDampingConstant,b,shearB]; positivity
  have hz₁:0<z₁:=hz₀.trans_le hz
  choose J hJ hJb using fun k:ℕ=>tube_exterior_frozen_amp_jets_dot high e Q j k
    (B:=B) hηmax hgmin hG hz₀ hz₁ hsmall hsmall2 hL hχ hζ hMid hD
  let C:=J 0+J 1+J 2
  have hC:0<C:=by unfold C; linarith [hJ 0,hJ 1,hJ 2]
  refine ⟨C,c,hC,hc,?_⟩
  intro R q η g hR hq hRet hRη hη hηm hgm hgG U V hU hV θ z hz' H
  have hz1:=hz₀.trans_le hz'.1
  have hR0:=zero_lt_one.trans_le hR
  have hq0:=zero_lt_one.trans_le hq
  have hg0:g≠0:=abs_pos.mp (hgmin.trans_le hgm)
  have hs:|η*g|≤ηmax*G:=by rw [abs_mul,abs_of_pos hη]; exact mul_le_mul hηm hgG (abs_nonneg _) hηmax
  have hs1:2*b*|η*g|≤1:=(mul_le_mul_of_nonneg_left hs (by unfold b shearB;positivity)).trans hsmall
  have hs2:b*(η*g)^2<1:=by
    have ht:(η*g)^2≤(ηmax*G)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
    exact (mul_le_mul_of_nonneg_left ht (by unfold b shearB; positivity)).trans_lt hsmall2
  have hH:=tube_exterior_base_z_smoothAt_dot high e Q j hL hχ hζ hMid hD hE θ
    hR0 hq0 hη hg0 hs1 hs2 hz1 hU hV
  refine ⟨hH,?_⟩
  intro k hk
  by_cases hsupp:((V,(z,U)),θ)∈tsupport (tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g)
  · let t:=tubeNonstatPhysicalTime e q η g z
    have hdetSupport: tubeNonstatPhysicalDetune e q η g z∈tsupport χ:=
      (tubeNonstatBase_true_tsupport high e L Q j χ ζ FreqMid D E
        (show 0<1/R by positivity) hq0 hη hg0 hs1 hs2 hsupp).2
    have hdet:|t-center b (q*z)|≤1/(16*b):=by
      apply abs_le.mpr
      simpa only [neg_div,mem_Icc,b,t,tubeNonstatPhysicalDetune] using hχS hdetSupport
    obtain ⟨ht,hgamma,_⟩:=tubeNonstatPhysicalDetune_exact (e:=e) (σ:=1/R)
      (show 0<1/R by positivity) hq0 hη hg0 hs1 hs2
      (y:=((V,(z,U)),θ)) (show ((V,(z,U)),θ)∈tubeNonstatPositive from ⟨hz1,hU,hV⟩)
    let X:=polarX (Real.sqrt U)
    let Y:=polarY (Real.sqrt V) θ
    let F:=tubeExteriorFrozenAmpDot high e L Q j χ ζ FreqMid D q X Y
    let x:=tubeExteriorScalarPointDot R q η g z
    have hx:x∈tubeHighChartCompact B ηmax gmin G z₀ 1:=
      tube_exterior_scalar_point_mem_dot hR hq hRet hη hηm hRη hgm hgG hz₀ hz'
    have hO:=tubeHighChartOpen_isOpen e
    have hxO:=tubeHighChartCompact_subset_open e B ηmax gmin G z₀ 1 hηmax hgmin hG
      hz₀ zero_lt_one hsmall hsmall2 hx
    have hF:ContDiffAt ℝ ∞ F x:=
      ((tube_exterior_frozen_scalar_smooth_dot high e Q j hL hχ hζ hMid hD).mul
        (tube_exterior_frozen_gaussian_smooth_dot e q X Y)).contDiffAt (hO.mem_nhds hxO)
    have hF' : ContDiffAt ℝ ∞ F
        (tubeExteriorScalarPointDot R q η g 0+z•tubeExteriorZDirDot):=by
      rw [←tube_exterior_scalar_point_line_dot]
      exact hF
    have hl:=tube_exterior_line_jet_dot (tubeExteriorScalarPointDot R q η g 0)
      tubeExteriorZDirDot tube_exterior_z_dir_norm_dot hF'
    let f:=fun w:ℝ=>F (tubeExteriorScalarPointDot R q η g w)
    have hf:ContDiffAt ℝ ∞ f z:=by
      simpa only [←tube_exterior_scalar_point_line_dot] using hl.1
    have hfb:‖iteratedDeriv k f z‖≤‖iteratedFDeriv ℝ k F x‖:=by
      simpa only [←tube_exterior_scalar_point_line_dot] using hl.2 k
    have he:H=ᶠ[𝓝 z] (fun w=>E (U,V)•f w):=by
      filter_upwards [Ioi_mem_nhds hz1] with w hw
      exact tube_exterior_base_frozen_eq_dot high e L Q j χ ζ FreqMid D E R q η g θ hw hU hV
    have heq:=((he.iteratedFDeriv ℝ k).eq_of_nhds)
    have hEqD:‖iteratedDeriv k H z‖=‖iteratedDeriv k (fun w=>E (U,V)•f w) z‖:=by
      simp only [←norm_iteratedFDeriv_eq_norm_iteratedDeriv,heq]
    have hJk:J k≤C:=by
      have hh:k=0∨k=1∨k=2:=by omega
      rcases hh with h|h|h <;> subst k <;> unfold C <;> linarith [hJ 0,hJ 1,hJ 2]
    have hGau:=hJb k hR hq hz1 hz'.2 ht hgamma hdet hx X Y
    have hEnergy:=tube_exterior_polar_energy_dot hq hU.le hV.le (θ:=θ)
    calc
      _=‖iteratedDeriv k (fun w=>E (U,V)•f w) z‖:=hEqD
      _=|E (U,V)| * ‖iteratedDeriv k f z‖:=by
        rw [←norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          iteratedFDeriv_const_smul_apply' (a:=E (U,V)) (hf.of_le (by simp)),
          norm_smul,Real.norm_eq_abs,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      _≤‖iteratedDeriv k f z‖:=mul_le_of_le_one_left (norm_nonneg _) (hE1 _)
      _≤‖iteratedFDeriv ℝ k F x‖:=hfb
      _≤J k*Real.exp (-(c/2)*highEnergy q X Y):=by rw [← neg_div]; exact hGau
      _≤C*Real.exp (-c*(U+V)):=by
        apply mul_le_mul hJk _ (by positivity) hC.le
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_left hEnergy (show 0≤c/2 by positivity)]
  · have he:tubeExteriorZBaseDot high e L Q j χ ζ FreqMid D E R q η g U V θ=ᶠ[𝓝 z] 0:=
      tube_exterior_base_z_eventually_zero_dot high e L Q j χ ζ FreqMid D E R q η g z U V θ hsupp
    have hEq:=((he.iteratedFDeriv ℝ k).eq_of_nhds)
    rw [←norm_iteratedFDeriv_eq_norm_iteratedDeriv,hEq,norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_const_zero,norm_zero]
    positivity

/-- The literal closed dyadic time support suffices. Both H and its
first derivative vanish at both endpoints by their continuity from
the exterior half-lines. No enlargement of the integral is needed. -/
theorem tube_exterior_base_endpoint_zero_dot (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    {R q η g z₀ z₁ U V:ℝ} (θ:ℝ)
    (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ):
    let H:=tubeExteriorZBaseDot high e L Q j χ ζ FreqMid D E R q η g U V θ
    ContDiffAt ℝ ∞ H z₀→ContDiffAt ℝ ∞ H z₁→
    H z₀=0 ∧ H z₁=0 ∧ deriv H z₀=0 ∧ deriv H z₁=0:=by
  intro H hL hR
  have hzero(w:ℝ)(hw:w∉Icc z₀ z₁):H=ᶠ[𝓝 w] 0:=by
    apply tube_exterior_base_z_eventually_zero_dot
    intro h
    exact hw (hDS ((tubeNonstatBase_tsupport high e L Q j χ ζ FreqMid D E (1/R) q η g h).1)).1
  have h0:H=ᶠ[𝓝[Iio z₀] z₀] 0:=by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hzero w (fun hx=>(not_lt_of_ge hx.1) hw)).eq_of_nhds
  have h1:H=ᶠ[𝓝[Ioi z₁] z₁] 0:=by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hzero w (fun hx=>(not_lt_of_ge hx.2) hw)).eq_of_nhds
  have hd0:deriv H=ᶠ[𝓝[Iio z₀] z₀] 0:=by
    filter_upwards [self_mem_nhdsWithin] with w hw
    simpa only [deriv_zero] using (hzero w (fun hx=>(not_lt_of_ge hx.1) hw)).deriv_eq
  have hd1:deriv H=ᶠ[𝓝[Ioi z₁] z₁] 0:=by
    filter_upwards [self_mem_nhdsWithin] with w hw
    simpa only [deriv_zero] using (hzero w (fun hx=>(not_lt_of_ge hx.2) hw)).deriv_eq
  exact ⟨tendsto_nhds_unique hL.continuousAt.continuousWithinAt (tendsto_const_nhds.congr' h0.symm),
    tendsto_nhds_unique hR.continuousAt.continuousWithinAt (tendsto_const_nhds.congr' h1.symm),
    tendsto_nhds_unique (tube_exterior_smooth_deriv_dot hL).continuousAt.continuousWithinAt
      (tendsto_const_nhds.congr' hd0.symm),
    tendsto_nhds_unique (tube_exterior_smooth_deriv_dot hR).continuousAt.continuousWithinAt
      (tendsto_const_nhds.congr' hd1.symm)⟩

#print axioms tube_exterior_z_dir_norm_dot
#print axioms tube_exterior_scalar_point_line_dot
#print axioms tube_exterior_polar_energy_dot
#print axioms tube_exterior_base_frozen_eq_dot
#print axioms tube_exterior_base_z_smoothAt_dot
#print axioms tube_exterior_base_z_eventually_zero_dot
#print axioms tube_exterior_actual_z_jets_dot
#print axioms tube_exterior_base_endpoint_zero_dot
end Wigner.Opposing.Tube
