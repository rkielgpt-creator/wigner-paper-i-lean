module
public import WignerOpposingTubeMiddleAngularIntegralDot

@[expose] public section

/-! Actual unnormalized middle-angle coefficient of the equal-energy
intermediate/high retained temporal packet. The angular factor is
exp(-inθ) and the temporal factor λ=Rq occurs exactly once in the
author's original. The separate common radial factor πP is not
included here; the outer signed g integration is also separate. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Filter
open Flandrin.OpposingTemporal Flandrin.OpposingTemporal.Stationary
open Flandrin.OpposingTemporal.Stationary.Local
open Flandrin.OpposingCutoff
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology Interval
attribute [local instance] Measure.Subtype.measureSpace

def tubeMiddleAngleKernelDot (high : Bool) (e L Q : ℝ) (j : ℕ)
    (χ : ℝ→ℂ) (ζ FreqMid : ℝ→ℝ) (D E : ℝ×ℝ→ℝ)
    (z₀ z₁ R q η g n θ t w : ℝ) : ℂ :=
  wave (-n*θ)*original z₀ z₁ (R*q) 1 (tubeMiddlePhaseDot e q η g θ)
    (tubeMiddleTemporalHDot high e L Q j χ ζ FreqMid D E R q η g θ) t w

def tubeMiddleAngularKernelDot (high : Bool) (e L Q : ℝ) (j : ℕ)
    (χ : ℝ→ℂ) (ζ FreqMid : ℝ→ℝ) (D E : ℝ×ℝ→ℝ)
    (z₀ z₁ R q η g n t w : ℝ) : ℂ :=
  ∫ θ in (0:ℝ)..(2*Real.pi),
    tubeMiddleAngleKernelDot high e L Q j χ ζ FreqMid D E z₀ z₁ R q η g n θ t w

theorem tube_middle_angle_kernel_apply_dot
    (high : Bool) (e L Q : ℝ) (j : ℕ)
    (χ : ℝ→ℂ) (ζ FreqMid : ℝ→ℝ) (D E : ℝ×ℝ→ℝ)
    (z₀ z₁ R q η g n θ t : ℝ) {a b : ℝ} (f : energy a b) :
    applyKernel (tubeMiddleAngleKernelDot high e L Q j χ ζ FreqMid D E
      z₀ z₁ R q η g n θ) f t =
      wave (-n*θ)*applyKernel
        (original z₀ z₁ (R*q) 1 (tubeMiddlePhaseDot e q η g θ)
          (tubeMiddleTemporalHDot high e L Q j χ ζ FreqMid D E R q η g θ)) f t := by
  simp only [applyKernel,tubeMiddleAngleKernelDot,mul_assoc,integral_const_mul]

theorem tube_middle_angle_kernel_zero_dot
    (high : Bool) (e L Q : ℝ) (j : ℕ)
    (χ : ℝ→ℂ) (ζ FreqMid : ℝ→ℝ) (D E : ℝ×ℝ→ℝ)
    (z₀ z₁ R q η g n θ : ℝ) {a b c d : ℝ}
    (hES : tsupport E⊆Ioo c d×ˢ Ioo a b)
    (t : ℝ) (ht : t∉Icc c d) (w : ℝ) (hw : w∈Icc a b) :
    tubeMiddleAngleKernelDot high e L Q j χ ζ FreqMid D E z₀ z₁ R q η g n θ t w=0 := by
  have hH (t : ℝ) (ht : t∉Icc c d) (w : ℝ) (_hw : w∈Icc a b)
      (z : ℝ) (_hz : z∈[[z₀,z₁]]) :
      tubeMiddleTemporalHDot high e L Q j χ ζ FreqMid D E R q η g θ z w t=0 := by
    by_contra hn
    have hs := tubeNonstatBase_tsupport high e L Q j χ ζ FreqMid D E (1/R) q η g
      (subset_tsupport _ hn)
    exact ht (Ioo_subset_Icc_self (hES hs.2).1)
  rw [tubeMiddleAngleKernelDot,original_support hH t ht w hw,mul_zero]

/-- The actual angularly weighted temporal kernel is jointly
continuous even though the normalized time coefficients need only be
regular on the positive collar. A continuous clipping of z to the
time interval changes none of the time integral. -/
theorem tube_middle_actual_angle_kernel_continuous_dot
    (high : Bool) (e Q : ℝ) (j : ℕ)
    {L : ℝ} (hL : 0<L) {χ : ℝ→ℂ} (hχ : ContDiff ℝ ∞ χ)
    {ζ : ℝ→ℝ} (hζ : LowPlateauDot ζ) {FreqMid : ℝ→ℝ} (hMid : ContDiff ℝ ∞ FreqMid)
    {D E : ℝ×ℝ→ℝ} (hD : ContDiff ℝ ∞ D) (hE : ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d r ηmax G R q η g : ℝ}
    (hz : z₀≤z₁) (hr : 0<r) (hzr : 0<z₀-r) (ha : 0<a) (hc : 0<c)
    (hηmax : 0≤ηmax) (hG : 0≤G)
    (hDS : tsupport D⊆Icc z₀ z₁×ˢ univ) (hES : tsupport E⊆Ioo c d×ˢ Ioo a b)
    (hsmall : 2*shearB e*(ηmax*G)≤1)
    (hsmall2 : shearB e*(ηmax*G)^2<1)
    (hR : 1≤R) (hq : 1≤q) (hη : 0<η) (hηm : η≤ηmax)
    (hg0 : g≠0) (hgG : |g|≤G) (n : ℝ) :
    Continuous (fun p : (ℝ×ℝ)×ℝ=>
      tubeMiddleAngleKernelDot high e L Q j χ ζ FreqMid D E
        z₀ z₁ R q η g n p.1.1 p.1.2 p.2) := by
  have hb : 0<shearB e:=by unfold shearB; positivity
  have hR0 : 0<R:=zero_lt_one.trans_le hR
  have hgδ : |η*g|≤ηmax*G:=by
    rw [abs_mul,abs_of_pos hη]
    exact mul_le_mul hηm hgG (abs_nonneg _) hηmax
  obtain ⟨hσ,hσ2⟩:=tubeNonstatGamma_small hη hηm hG hgG hsmall hsmall2
  have hS:=tubeNonstatBase_smooth high e Q j hL hχ hζ hMid hD hE
    (by linarith : 0<z₀) ha hc hDS
    (hES.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    (by positivity : 0<1/R) (zero_lt_one.trans_le hq) hη hg0 hσ hσ2
  obtain ⟨_m,_hm,hA,hC,_hslopes⟩:=tube_temporal_time_controls_dot hb
    (mul_nonneg hηmax hG) hsmall2 hz hr hzr
  let i:=tubeTemporalBandIndex hq hgδ
  let κ := fun z : ℝ=>max z₀ (min z₁ z)
  have hκ : Continuous κ:=continuous_const.max (continuous_const.min continuous_id)
  have hκS (z : ℝ) : κ z∈Icc z₀ z₁ :=
    ⟨le_max_left _ _,max_le hz (min_le_left _ _)⟩
  have hκfix (z : ℝ) (hz' : z∈Icc z₀ z₁) : κ z=z := by
    simp only [κ,min_eq_right hz'.2,max_eq_right hz'.1]
  have hα : Continuous (fun z=>tubeTemporalA (shearB e) i (κ z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (hA.smooth i _ (collar.inside hr (hκS z))).continuousAt.comp hκ.continuousAt
  have hγ : Continuous (fun z=>tubeTemporalC (shearB e) i (κ z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (hC.smooth i _ (collar.inside hr (hκS z))).continuousAt.comp hκ.continuousAt
  let Θ := fun (θ z w t : ℝ)=>
    z-tubeTemporalA (shearB e) i (κ z)*t-
      tubeTemporalC (shearB e) i (κ z)*w+
      (q*η)*g*Real.sqrt t*Real.sqrt w*Real.cos θ
  have hΘ : Continuous (fun p : ((ℝ×ℝ)×ℝ)×ℝ=>
      Θ p.1.1.1 p.2 p.1.2 p.1.1.2) := by
    dsimp [Θ]
    apply Continuous.add
    · exact (continuous_snd.sub ((hα.comp continuous_snd).mul continuous_fst.fst.snd)).sub
        ((hγ.comp continuous_snd).mul continuous_fst.snd)
    · fun_prop
  have hH : Continuous (fun p : ((ℝ×ℝ)×ℝ)×ℝ=>
      tubeMiddleTemporalHDot high e L Q j χ ζ FreqMid D E
        R q η g p.1.1.1 p.2 p.1.2 p.1.1.2) :=
    hS.continuous.comp (by
      change Continuous (fun p : ((ℝ×ℝ)×ℝ)×ℝ => ((p.1.2,(p.2,p.1.1.2)),p.1.1.1))
      fun_prop)
  have hΘeq (θ z w t : ℝ) (hz' : z∈Icc z₀ z₁) :
      Θ θ z w t=tubeMiddlePhaseDot e q η g θ z w t := by
    rw [tube_middle_phase_literal_dot]
    simp [Θ,hκfix z hz',tubeTemporalA,tubeTemporalC,i,tubeTemporalBandIndex_val_dot]
  have hInner : Continuous (fun p : (ℝ×ℝ)×ℝ=>
      (↑((R*q)*1):ℂ)*∫ z in z₀..z₁,
        tubeMiddleTemporalHDot high e L Q j χ ζ FreqMid D E
          R q η g p.1.1 z p.2 p.1.2 * wave ((R*q)*Θ p.1.1 z p.2 p.1.2)) :=
    continuous_const.mul (continuous_interval
      (hH.mul (wave_continuous.comp (continuous_const.mul hΘ))) z₀ z₁)
  have he : (fun p : (ℝ×ℝ)×ℝ=>
      tubeMiddleAngleKernelDot high e L Q j χ ζ FreqMid D E
        z₀ z₁ R q η g n p.1.1 p.1.2 p.2)=
      (fun p=>wave (-n*p.1.1)*((↑((R*q)*1):ℂ)*∫ z in z₀..z₁,
        tubeMiddleTemporalHDot high e L Q j χ ζ FreqMid D E
          R q η g p.1.1 z p.2 p.1.2*wave ((R*q)*Θ p.1.1 z p.2 p.1.2))) := by
    funext p
    unfold tubeMiddleAngleKernelDot original
    apply congrArg (fun I : ℂ=>wave (-n*p.1.1)*((↑((R*q)*1):ℂ)*I))
    apply intervalIntegral.integral_congr
    intro z hz'
    rw [uIcc_of_le hz] at hz'
    dsimp only
    rw [hΘeq p.1.1 z p.2 p.1.2 hz']
  rw [he]
  exact (wave_continuous.comp (continuous_const.mul continuous_fst.fst)).mul hInner

/-- The actual equal-energy middle block in both the intermediate
and retained high ranges. All angles have already been integrated
with the original Fourier coefficient e^{-inθ}. The common prefactor
πP and the subsequent signed g integration are not part of this
local temporal estimate. -/
theorem tube_middle_actual_angular_bounds_of_unit_dot
    (high : Bool) (e Q : ℝ) (j : ℕ)
    {L : ℝ} (hL : 0<L) {χ : ℝ→ℂ} (hχ : ContDiff ℝ ∞ χ)
    {ζ : ℝ→ℝ} (hζ : LowPlateauDot ζ) {FreqMid : ℝ→ℝ} (hMid : ContDiff ℝ ∞ FreqMid)
    {D E : ℝ×ℝ→ℝ} (hD : ContDiff ℝ ∞ D) (hE : ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d ηmax gmin G r : ℝ}
    (hηmax : 0≤ηmax) (hgmin : 0<gmin) (hG : 0≤G)
    (hz : z₀≤z₁)
    (hr : 0<r) (hzr : 0<z₀-r) (har : 0<a-r) (hcr : 0<c-r)
    (hDS : tsupport D⊆Icc z₀ z₁×ˢ univ) (hES : tsupport E⊆Ioo c d×ˢ Ioo a b)
    (hsmall : 2*shearB e*(ηmax*G)≤1)
    (hsmall2 : shearB e*(ηmax*G)^2<1)
    {s K₀ J₀ : ℝ} (hK₀ : 0≤K₀) (hJ₀ : 0≤J₀)
    (hest : ∀ i : TubeMiddleIndexDot high ηmax gmin G s,
      estimates a b z₀ z₁ (i.R*i.q) i.q 1 K₀ J₀
        (tubeMiddlePhaseDot e i.q i.η i.g i.θ)
        (tubeMiddleTemporalHDot high e L Q j χ ζ FreqMid D E i.R i.q i.η i.g i.θ)) :
    ∃ K J : ℝ,0≤K ∧ 0≤J ∧
      ∀ {R q η g : ℝ},1≤R→1≤q→q^2≤R→1≤R*η→
        0<η→η≤ηmax→gmin≤|g|→|g|≤G→(high=false→q=1)→q*η≤s→
        ∀ (n : ℝ) (f : energy a b),
          let F:=applyKernel (tubeMiddleAngularKernelDot high e L Q j χ ζ FreqMid D E
            z₀ z₁ R q η g n) f
          MemLp F 2 ∧ ltwo F≤K*Real.sqrt (R*q)*‖f‖ ∧
            ltwo F≤J*Real.sqrt q*‖f‖ := by
  have hπ : 0≤2*Real.pi := by positivity
  refine ⟨2*Real.pi*K₀,2*Real.pi*J₀,mul_nonneg hπ hK₀,mul_nonneg hπ hJ₀,?_⟩
  intro R q η g hR hq hqR hRη hη hηm hgm hgG hmid hsmallh n f
  have hg0 : g≠0:=abs_pos.mp (hgmin.trans_le hgm)
  let K:=tubeMiddleAngleKernelDot high e L Q j χ ζ FreqMid D E z₀ z₁ R q η g n
  let F:=fun θ=>applyKernel (K θ) f
  have hK := tube_middle_actual_angle_kernel_continuous_dot high e Q j hL hχ hζ hMid hD hE
    hz hr hzr (by linarith : 0<a) (by linarith : 0<c) hηmax hG hDS hES
    hsmall hsmall2 hR hq hη hηm hg0 hgG n
  have hF : Continuous (Function.uncurry F):=
    tube_angular_kernel_output_continuous_dot hK f
  have hFs : ∀ θ t,t∉Icc c d→F θ t=0 := by
    intro θ t ht
    unfold F applyKernel
    have hz' (w : Icc a b) : K θ t w=0 :=
      tube_middle_angle_kernel_zero_dot high e L Q j χ ζ FreqMid D E
        z₀ z₁ R q η g n θ hES t ht w w.property
    simp only [hz',zero_mul,integral_zero]
  have hFbounds (θ : ℝ) (hθ : θ∈Icc (0:ℝ) (2*Real.pi)) :
      ltwo (F θ)≤K₀*Real.sqrt (R*q)*‖f‖ ∧ ltwo (F θ)≤J₀*Real.sqrt q*‖f‖ := by
    let i : TubeMiddleIndexDot high ηmax gmin G s :=
      ⟨R,q,η,g,θ,hR,hq,hqR,hRη,hη,hηm,hgm,hgG,hmid,hθ,hsmallh⟩
    obtain ⟨_,h₁,h₂⟩:=hest i f
    have he : F θ=(fun t=>wave (-n*θ)*applyKernel
        (original z₀ z₁ (R*q) 1 (tubeMiddlePhaseDot e q η g θ)
          (tubeMiddleTemporalHDot high e L Q j χ ζ FreqMid D E R q η g θ)) f t) := by
      funext t
      exact tube_middle_angle_kernel_apply_dot high e L Q j χ ζ FreqMid D E
        z₀ z₁ R q η g n θ t f
    rw [he,tube_angular_wave_ltwo_dot]
    exact ⟨by simpa [i] using h₁,by simpa [i] using h₂⟩
  obtain ⟨hmem,hrough⟩:=tube_angular_ltwo_integral_dot hF hπ (by positivity)
    hFs (fun θ hθ=>(hFbounds θ hθ).1)
  obtain ⟨_,hrefined⟩:=tube_angular_ltwo_integral_dot hF hπ (by positivity)
    hFs (fun θ hθ=>(hFbounds θ hθ).2)
  have he : applyKernel (tubeMiddleAngularKernelDot high e L Q j χ ζ FreqMid D E
      z₀ z₁ R q η g n) f=(fun t=>∫ θ in (0:ℝ)..(2*Real.pi),F θ t) := by
    funext t
    exact tube_angular_kernel_apply_dot hπ hK f t
  dsimp only
  rw [he]
  exact ⟨hmem,by simpa only [mul_assoc] using hrough,by simpa only [mul_assoc] using hrefined⟩

/-- Fixed-cutoff convenience form, unchanged mathematical statement. -/
theorem tube_middle_actual_angular_bounds_dot
    (high : Bool) (e Q : ℝ) (j : ℕ)
    {L : ℝ} (hL : 0<L) {χ : ℝ→ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hχS : tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
    {ζ : ℝ→ℝ} (hζ : LowPlateauDot ζ) {FreqMid : ℝ→ℝ} (hMid : ContDiff ℝ ∞ FreqMid)
    {D E : ℝ×ℝ→ℝ} (hD : ContDiff ℝ ∞ D) (hE : ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d ηmax gmin G r : ℝ}
    (hηmax : 0≤ηmax) (hgmin : 0<gmin) (hG : 0≤G)
    (hz : z₀≤z₁) (hab : a≤b) (hcd : c≤d)
    (hr : 0<r) (hzr : 0<z₀-r) (har : 0<a-r) (hcr : 0<c-r)
    (hDS : tsupport D⊆Icc z₀ z₁×ˢ univ) (hES : tsupport E⊆Ioo c d×ˢ Ioo a b)
    (hz2 : high=true→z₁≤2)
    (hsmall : 2*shearB e*(ηmax*G)≤1)
    (hsmall2 : shearB e*(ηmax*G)^2<1) :
    ∃ s K J : ℝ,0<s ∧ s≤1 ∧ 0≤K ∧ 0≤J ∧
      ∀ {R q η g : ℝ},1≤R→1≤q→q^2≤R→1≤R*η→
        0<η→η≤ηmax→gmin≤|g|→|g|≤G→(high=false→q=1)→q*η≤s→
        ∀ (n : ℝ) (f : energy a b),
          let F:=applyKernel (tubeMiddleAngularKernelDot high e L Q j χ ζ FreqMid D E
            z₀ z₁ R q η g n) f
          MemLp F 2 ∧ ltwo F≤K*Real.sqrt (R*q)*‖f‖ ∧
            ltwo F≤J*Real.sqrt q*‖f‖ := by
  obtain ⟨s,hs,hs1,K₀,J₀,hK₀,hJ₀,hest⟩:=
    tube_middle_actual_temporal_unit_dot high e Q j hL hχ hχS hζ hMid hD hE
      hηmax hgmin hG hz hab hcd hr hzr har hcr hDS hES hz2 hsmall hsmall2
  obtain ⟨K,J,hK,hJ,hbounds⟩:=tube_middle_actual_angular_bounds_of_unit_dot
    high e Q j hL hχ hζ hMid hD hE hηmax hgmin hG hz hr hzr har hcr hDS hES
    hsmall hsmall2 hK₀ hJ₀ hest
  exact ⟨s,K,J,hs,hs1,hK,hJ,hbounds⟩

#print axioms tube_middle_angle_kernel_apply_dot
#print axioms tube_middle_angle_kernel_zero_dot
#print axioms tube_middle_actual_angle_kernel_continuous_dot
#print axioms tube_middle_actual_angular_bounds_of_unit_dot
#print axioms tube_middle_actual_angular_bounds_dot
end Wigner.Opposing.Tube
end
