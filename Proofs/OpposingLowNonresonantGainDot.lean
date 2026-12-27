module
public import OpposingLowNonresonantKernelDot

@[expose] public section

/-! # Phase-retaining signed g integration and true L² gain -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingCutoff Flandrin.OpposingByParts Flandrin.OpposingTemporal
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace

variable {e β a b c d r δ μ δ₀ L : ℝ}

def nonresRateDot (s : Params) := s.lambda*s.eta*lowNonresScaleDot s.q s.eta

theorem nonres_rate_pos_dot {s : Params} (h : Shell δ₀ L s) :
    0<nonresRateDot s :=
  mul_pos (mul_pos (mul_pos (zero_lt_one.trans_le h.R) h.q) h.eta)
    (lowNonresScale_pos_dot h.q)

/-- Signed g support is allowed to meet both closed endpoints. The
central open gap contributes exactly zero. -/
theorem nonres_signed_split_dot {f : ℝ → ℂ} (hf : Continuous f)
    (hz : ∀ g∉gBand, f g=0) :
    (∫ g in (-2:ℝ)..2, f g) =
      (∫ g in (-2:ℝ)..(-(1/2)), f g)+(∫ g in (1/2:ℝ)..2, f g) := by
  have h0 : (∫ g in (-(1/2):ℝ)..1/2, f g)=0 := by
    rw [← intervalIntegral.integral_zero (a:=-(1/2:ℝ)) (b:=1/2)]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro g hg
    apply hz g
    intro h
    exact (not_lt_of_ge h.1) (abs_lt.mpr hg)
  have h (u v : ℝ) := hf.intervalIntegrable u v (μ:=volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h (-2) (1/2)) (h (1/2) 2),
    ← intervalIntegral.integral_add_adjacent_intervals (h (-2) (-(1/2))) (h (-(1/2)) (1/2)),
    h0,add_zero]

/-- The closed spatial support of the original physical amplitude
also supports every g-adjoint derivative. -/
theorem nonres_aux_spatial_zero_dot {R A : VAmplitude} {S : Set Physical}
    (hS : IsClosed S) (hA : ∀ p∉S, ∀ g, A (p,g)=0)
    (n : ℕ) (p : Physical) (hp : p∉S) (g : ℝ) :
    paramIBPAuxDot R A n (p,g)=0 := by
  have hAs : Function.support A⊆S×ˢ(univ:Set ℝ) := by
    intro x hx
    refine ⟨?_,mem_univ _⟩
    by_contra hn
    exact hx (hA x.1 hn x.2)
  have hAt : tsupport A⊆S×ˢ(univ:Set ℝ) :=
    closure_minimal hAs (hS.prod isClosed_univ)
  by_contra hn
  exact hp (hAt (paramIBPAux_tsupport_subset_dot R A n
    (subset_tsupport _ hn))).1

/-- Pointwise exact g identity on both signs, with the unchanged
author temporal phase. The large phase remains for the L² estimate. -/
theorem nonres_point_IBP_dot {s : Params} (hp : Panel a b c d r)
    (hb : Band β δ μ) (hd : 2*δ₀≤δ) (hS : Shell δ₀ L s)
    {R A : VAmplitude} (hR : ContDiff ℝ ∞ R) (hA : ContDiff ℝ ∞ A)
    (hAnn : ∀ p g, g∉gBand → A (p,g)=0)
    {p : Physical} (hP : p∈basicBox a b c d)
    (hInv : ∀ g∈gBand, R (p,g)*
      (lowNonresNormalizedDerivativeDot β (nonresChartDot s (p,g)):ℂ)=1)
    (N : ℕ) :
    ((nonresRateDot s:ℂ)*Complex.I)^N *
      (∫ g in (-2:ℝ)..2, nonresIntegrandDot β s A (p,g)) =
    (-1:ℂ)^N *
      ∫ g in (-2:ℝ)..2, nonresIntegrandDot β s (paramIBPAuxDot R A N) (p,g) := by
  have hδ : δ₀≤1 := by linarith [hb.small]
  let T := nonresRateDot s
  let θ := lowNonresPhaseDot β s p.2.1 p.2.2 p.1
  let d := fun g => lowNonresNormalizedDerivativeDot β (nonresChartDot s (p,g))
  have hU : 0<p.2.2 := (hp.margin.trans hp.right).trans_le hP.2.2.1
  have hW : 0<p.1 := (hp.margin.trans hp.left).trans_le hP.1.1
  have hz := (hp.box hP).2.1
  have hV (g : ℝ) (hg : g∈gBand) : Valid δ (withG s g) :=
    ((hS.within hg).valid hδ).mono hd
  have hθ (g : ℝ) (hg : g∈gBand) : HasDerivAt θ (T*d g) g :=
    lowNonres_author_phase_derivative_dot hb (hV g hg) hz hU.le hW.le
  have hDom (g : ℝ) (hg : g∈gBand) :
      nonresChartDot s (p,g)∈lowNonresSmoothDomainDot β := by
    have ht := (hV g hg).time_pos hb hz
    have hγ := (hV g hg).detuning hb hz
    change (0:ℝ)<1+β*(s.q*p.2.1)^2+2*β*(s.q*p.2.1)*(s.eta*g) ∧ 0<p.2.2 ∧ 0<p.1
    refine ⟨?_,hU,hW⟩
    change gamma β (s.q*p.2.1) ((withG s g).time β p.2.1)=s.eta*g at hγ
    rw [← hγ,← gamma_identity (zero_lt_one.trans_le hb.base).ne'
      (mul_pos hS.q (times_pos hz)).ne']
    positivity
  have hdc : ContinuousOn d gBand :=
    (lowNonresNormalized_smooth_dot β).continuousOn.comp
      ((nonresChart_smooth_dot s).continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn hDom
  have hNeg : [[(-2:ℝ),-(1/2)]]⊆gBand := by
    rw [uIcc_of_le (by norm_num)]
    intro g hg
    have hg' : g≤0 := by linarith [hg.2]
    change (1/2:ℝ)≤|g| ∧ |g|≤2
    rw [abs_of_nonpos hg']
    constructor <;> linarith [hg.1,hg.2]
  have hPos : [[(1/2:ℝ),2]]⊆gBand := by
    rw [uIcc_of_le (by norm_num)]
    intro g hg
    have hg' : 0≤g := by linarith [hg.1]
    change (1/2:ℝ)≤|g| ∧ |g|≤2
    rw [abs_of_nonneg hg']
    exact ⟨hg.1,hg.2⟩
  have hEnds (n : ℕ) := paramIBPAux_annular_endpoints_dot hR hA hAnn n p
  have hIneg := paramIBP_wave_flat_identity_dot hR hA p
    (a:=-2) (b:=-(1/2)) (L:=T) (θ:=θ) (d:=d)
    (fun n=>⟨(hEnds n).1,(hEnds n).2.1⟩)
    (fun g hg=>hθ g (hNeg hg)) (hdc.mono hNeg)
    (fun g hg=>hInv g (hNeg hg)) N
  have hIpos := paramIBP_wave_flat_identity_dot hR hA p
    (a:=1/2) (b:=2) (L:=T) (θ:=θ) (d:=d)
    (fun n=>⟨(hEnds n).2.2.1,(hEnds n).2.2.2⟩)
    (fun g hg=>hθ g (hPos hg)) (hdc.mono hPos)
    (fun g hg=>hInv g (hPos hg)) N
  have hcontθ : Continuous θ := by
    unfold θ lowNonresPhaseDot angularPhaseInGamma angularT
    fun_prop (disch := positivity)
  have hFcont (F : VAmplitude) (hF : ContDiff ℝ ∞ F) :
      Continuous (fun g=>nonresIntegrandDot β s F (p,g)) :=
    (hF.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (wave_continuous.comp hcontθ)
  have hzA (g : ℝ) (hg : g∉gBand) : nonresIntegrandDot β s A (p,g)=0 := by
    simp [nonresIntegrandDot,hAnn p g hg]
  have hzF (g : ℝ) (hg : g∉gBand) :
      nonresIntegrandDot β s (paramIBPAuxDot R A N) (p,g)=0 := by
    simp [nonresIntegrandDot,paramIBPAux_annular_zero_dot hAnn N p g hg]
  rw [nonres_signed_split_dot (hFcont A hA) hzA,
    nonres_signed_split_dot (hFcont _ (paramIBPAux_smooth_dot hR hA N)) hzF,
    mul_add,mul_add]
  exact congrArg₂ (· + ·) hIneg hIpos

/-- Exact integrated-kernel identity. Fubini in z/g is not needed for
this algebraic step; the original physical integration is z then g. -/
theorem nonres_integrated_IBP_dot {s : Params} (hp : Panel a b c d r)
    (hb : Band β δ μ) (hd : 2*δ₀≤δ) (hS : Shell δ₀ L s)
    {R A : VAmplitude} (hR : ContDiff ℝ ∞ R) (hA : ContDiff ℝ ∞ A)
    {S : Set Physical} (hSc : IsClosed S) (hSbox : S⊆basicBox a b c d)
    (hSpace : ∀ p∉S, ∀ g, A (p,g)=0)
    (hAnn : ∀ p g, g∉gBand → A (p,g)=0)
    (hInv : ∀ p∈basicBox a b c d, ∀ g∈gBand, R (p,g)*
      (lowNonresNormalizedDerivativeDot β (nonresChartDot s (p,g)):ℂ)=1)
    (N : ℕ) (U W : ℝ) :
    ((nonresRateDot s:ℂ)*Complex.I)^N * nonresIntegratedDot β s A (-2) 2 U W =
      (-1:ℂ)^N*nonresIntegratedDot β s (paramIBPAuxDot R A N) (-2) 2 U W := by
  let Z : ℂ := ((nonresRateDot s:ℂ)*Complex.I)^N
  let H : ℂ := (-1:ℂ)^N
  let P : ℂ := (s.lambda*s.rho:ℝ)
  let f (z : ℝ) := ∫ g in (-2:ℝ)..2, nonresIntegrandDot β s A ((W,z,U),g)
  let h (z : ℝ) := ∫ g in (-2:ℝ)..2,
    nonresIntegrandDot β s (paramIBPAuxDot R A N) ((W,z,U),g)
  change Z*(P*∫ z in (1/2:ℝ)..2, f z)=H*(P*∫ z in (1/2:ℝ)..2,h z)
  have he (z : ℝ) : Z*f z=H*h z := by
    by_cases hz : (W,z,U)∈basicBox a b c d
    · exact nonres_point_IBP_dot hp hb hd hS hR hA hAnn hz (hInv _ hz) N
    · have hz' : (W,z,U)∉S := fun hs=>hz (hSbox hs)
      simp [f,h,nonresIntegrandDot,hSpace _ hz',
        nonres_aux_spatial_zero_dot hSc hSpace N _ hz']
  calc
    _ = P*∫ z in (1/2:ℝ)..2, Z*f z := by
      rw [intervalIntegral.integral_const_mul,mul_left_comm]
    _ = P*∫ z in (1/2:ℝ)..2, H*h z := by simp only [he]
    _ = _ := by rw [intervalIntegral.integral_const_mul,mul_left_comm]

/-- Integrate the genuinely bounded fixed-g operators on the whole
[-2,2]. The gap is zero; the factor is its finite interval length. -/
theorem nonres_integrated_bound_dot {s : Params} {F : VAmplitude}
    (hb : 0<β) (hq : 0<s.q) (hF : Continuous F)
    (hSpace : ∀ p∉basicBox a b c d, ∀ g, F (p,g)=0)
    (hAnn : ∀ p g, g∉gBand → F (p,g)=0)
    {C : ℝ} (hC : 0≤C)
    (hg : ∀ g∈gBand, Bound a b (nonresGKernelDot β s F g) C) :
    Bound a b (nonresIntegratedDot β s F (-2) 2) (4*C) := by
  have hZ (x : VPoint) (hx : x.1.2.1∉Icc (1/2:ℝ) 2) : F x=0 :=
    hSpace x.1 (fun hx' =>hx hx'.2.1) x.2
  have hc := nonres_integrand_continuous_dot hb hq hF hZ
  have hj := nonres_g_kernel_joint_dot hc
  have hOut (U : ℝ) (hU : U∉Icc c d) (g W : ℝ) :
      nonresGKernelDot β s F g U W=0 := by
    have hz (z : ℝ) : F ((W,z,U),g)=0 :=
      hSpace (W,z,U) (fun hx=>hU hx.2.2) g
    simp [nonresGKernelDot,nonresIntegrandDot,hz]
  have hAll (g : ℝ) (_hg : g∈Icc (-2:ℝ) 2) :
      Bound a b (nonresGKernelDot β s F g) C := by
    by_cases h : g∈gBand
    · exact hg g h
    · have he : nonresGKernelDot β s F g = fun _ _=>(0:ℂ) := by
        funext U W
        simp [nonresGKernelDot,nonresIntegrandDot,hAnn _ _ h]
      rw [he]
      intro u
      have hz : applyKernel (fun _ _=>(0:ℂ)) u = fun _=>(0:ℂ) := by
        funext x
        simp [applyKernel]
      rw [hz]
      refine ⟨by simp,?_⟩
      simpa [ltwo] using mul_nonneg hC (norm_nonneg u)
  rw [nonres_integrated_swap_dot (by norm_num : (-2:ℝ)≤2) hc]
  exact (nonres_interval_bound_dot (by norm_num : (-2:ℝ)<2) hj
    (isCompact_Icc (a:=c) (b:=d)) hOut hC hAll).mono (by norm_num)

/-- Elementary combination of the undifferentiated and repeated-g
bounds. This retains the exact manuscript one-plus decay factor. -/
theorem nonres_decay_combine_dot {X C0 CN C T : ℝ} (hC : 0≤C)
    (hT : 0<T) (h₀ : C0≤C) (hN : CN≤C) (n : ℕ)
    (hx₀ : X≤C0) (hxN : X≤CN/T^n) :
    X≤(2:ℝ)^n*C/(1+T)^n := by
  by_cases h : T≤1
  · have hpow : (1+T)^n≤(2:ℝ)^n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have hC' : C≤(2:ℝ)^n*C/(1+T)^n := by
      apply (le_div_iff₀ (pow_pos (by positivity : 0<1+T) _)).mpr
      exact (mul_le_mul_of_nonneg_left hpow hC).trans_eq (mul_comm _ _)
    exact (hx₀.trans h₀).trans hC'
  · have hpow : (1+T)^n≤(2*T)^n :=
      pow_le_pow_left₀ (by positivity) (by linarith [lt_of_not_ge h]) n
    have hC' : C/T^n≤(2:ℝ)^n*C/(1+T)^n := by
      apply (div_le_div_iff₀ (pow_pos hT _) (pow_pos (by positivity : 0<1+T) _)).mpr
      rw [mul_pow] at hpow
      exact (mul_le_mul_of_nonneg_left hpow hC).trans_eq (by ring)
    exact (hxN.trans (div_le_div_of_nonneg_right hN (pow_nonneg hT.le _))).trans hC'

#print axioms nonres_rate_pos_dot
#print axioms nonres_signed_split_dot
#print axioms nonres_aux_spatial_zero_dot
#print axioms nonres_point_IBP_dot
#print axioms nonres_integrated_IBP_dot
#print axioms nonres_integrated_bound_dot
#print axioms nonres_decay_combine_dot
end Flandrin.OpposingTemporal.Stationary.Low
