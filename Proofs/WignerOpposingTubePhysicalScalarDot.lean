module
public import WignerOpposingTubeBandCoefficientsDot
public import WignerOpposingTubeResidualDot
public import WignerOpposingTubeSignedKernelDot
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-! Exact physical normalized scalar/j-weight/Jacobian amplitude for
the original tube band. These functions contain the actual Δ branch,
denominator, Gaussian kernel prefactor, and dt/dγ Jacobian. The pure
oscillation exp(iRqz) and the displayed q power are extracted exactly,
not omitted from an assumed amplitude. -/
noncomputable section
namespace Wigner.Opposing.Tube
open scoped ContDiff ComplexConjugate
open Set

def tubeNormFrequency (a z:ℝ):ℂ := frequency a z

def tubeLowWeightDelta (e:ℝ) (p:LowResidualPoint):ℂ :=
  let b:=shearB e
  let q:=p.2.1.1
  let s:=tubeNormFrequency p.1 p.2.2
  (1+(q:ℂ)*s)*(1+(b:ℂ)*(q:ℂ)*s)+(lowRad b p.2:ℂ)

def tubeLowWeightDen (e:ℝ) (p:LowResidualPoint):ℂ :=
  let q:=p.2.1.1
  let s:=tubeNormFrequency p.1 p.2.2
  (e:ℂ)^2*(q:ℂ)^2*s^2+4*(lowRad (shearB e) p.2:ℂ)

def tubeHighWeightDelta (e:ℝ) (p:HighResidualPoint):ℂ :=
  let b:=shearB e
  let a:=p.1.1
  let σ:=p.1.2*p.2.1.1
  let h:=p.2.1.1
  let g:=p.2.1.2
  let z:=p.2.2
  ((2*h+(1+b)*a+b*σ*a+2*b*z*g:ℝ):ℂ)+
    ((z*(1+b+2*b*σ):ℝ):ℂ)*Complex.I

def tubeHighWeightDen (e:ℝ) (p:HighResidualPoint):ℂ :=
  let s:=tubeNormFrequency p.1.1 p.2.2
  (e:ℂ)^2*s^2+4*(highRad (shearB e) p.2:ℂ)

def tubeLowScalarNormalized (e:ℝ) (j:ℕ) (p:LowResidualPoint):ℂ :=
  let b:=shearB e
  let s:=tubeNormFrequency p.1 p.2.2
  (e:ℂ)*Complex.exp 1*(tubeLowWeightDelta e p)^((j:ℂ)/2)/
      ((Real.pi:ℂ)*tubeLowWeightDen e p) *
    (4*(Real.pi:ℂ)*(b:ℂ)*s)^(-2:ℤ) *
    ((2*b*p.2.2/lowRoot b p.2:ℝ):ℂ)

def tubeHighScalarNormalized (e:ℝ) (j:ℕ) (p:HighResidualPoint):ℂ :=
  let b:=shearB e
  let s:=tubeNormFrequency p.1.1 p.2.2
  (e:ℂ)*Complex.exp 1*(tubeHighWeightDelta e p)^((j:ℂ)/2)/
      ((Real.pi:ℂ)*tubeHighWeightDen e p) *
    (4*(Real.pi:ℂ)*(b:ℂ)*s)^(-2:ℤ) *
    ((2*b*p.2.2/highRoot b p.2:ℝ):ℂ)

theorem tube_normalized_frequency_exact (σ q z:ℝ) (hq: q≠0) :
    frequency σ (q*z)=(q:ℂ)*tubeNormFrequency (σ/q) z := by
  unfold tubeNormFrequency frequency
  push_cast
  field_simp [show (q:ℂ)≠0 by exact_mod_cast hq]

theorem tube_actual_low_scalar_geometry {e σ q z t:ℝ} (hq:0<q) (hz:0<z) (ht:0<t) :
    let b:=shearB e
    let g:=gamma b (q*z) t
    let p:LowResidualPoint:=(σ/q,((q,g),z))
    t/2=lowRoot b p.2 ∧
      delta b (frequency σ (q*z)) t=tubeLowWeightDelta e p ∧
      denominator e (frequency σ (q*z)) t=tubeLowWeightDen e p := by
  intro b g p
  have hb:0<b:=by dsimp [b,shearB]; positivity
  have hτ:0<q*z:=by positivity
  have hG:=gamma_identity (t:=t) hb.ne' hτ.ne'
  change t^2/4=1+b*(q*z)^2+2*b*(q*z)*g at hG
  have hd:lowRad b p.2=(t/2)^2 := by unfold p lowRad; dsimp; nlinarith only [hG]
  have hRoot:t/2=lowRoot b p.2 := by unfold lowRoot; rw [hd,Real.sqrt_sq (by positivity)]
  have hfreq:=tube_normalized_frequency_exact σ q z hq.ne'
  refine ⟨hRoot,?_,?_⟩
  · unfold tubeLowWeightDelta
    change delta b (frequency σ (q*z)) t =
      (1+(q:ℂ)*tubeNormFrequency (σ/q) z)*(1+(b:ℂ)*(q:ℂ)*tubeNormFrequency (σ/q) z)
         +(lowRad b p.2:ℂ)
    rw [hd]
    unfold delta
    rw [hfreq]
    push_cast
    ring
  · unfold tubeLowWeightDen
    change denominator e (frequency σ (q*z)) t=
      (e:ℂ)^2*(q:ℂ)^2*(tubeNormFrequency (σ/q) z)^2+4*(lowRad b p.2:ℂ)
    rw [hfreq,hd]
    unfold denominator
    push_cast
    ring

theorem tube_actual_high_scalar_geometry {e σ q z t:ℝ} (hq:0<q) (hz:0<z) (ht:0<t) :
    let b:=shearB e
    let g:=gamma b (q*z) t
    let p:HighResidualPoint:=((σ/q,σ*q),((1/q,g),z))
    t/(2*q)=highRoot b p.2 ∧
      delta b (frequency σ (q*z)) t=(q:ℂ)*tubeHighWeightDelta e p ∧
      denominator e (frequency σ (q*z)) t=(q:ℂ)^2*tubeHighWeightDen e p := by
  intro b g p
  have hb:0<b:=by dsimp [b,shearB]; positivity
  have hτ:0<q*z:=by positivity
  have hG:=gamma_identity (t:=t) hb.ne' hτ.ne'
  change t^2/4=1+b*(q*z)^2+2*b*(q*z)*g at hG
  have hd:highRad b p.2=(t/(2*q))^2 := by
    unfold highRad p
    field_simp [hq.ne']
    nlinarith only [hG]
  have hRoot:t/(2*q)=highRoot b p.2 := by unfold highRoot; rw [hd,Real.sqrt_sq (by positivity)]
  have hfreq:=tube_normalized_frequency_exact σ q z hq.ne'
  refine ⟨hRoot,?_,?_⟩
  · apply Complex.ext
    · rw [delta_re]
      unfold tubeHighWeightDelta
      simp only [p,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,mul_one]
      field_simp [hq.ne']
      nlinarith only [hG]
    · rw [delta_im]
      unfold tubeHighWeightDelta
      simp only [p,Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,zero_add,add_zero,mul_one]
      field_simp [hq.ne']
      ring
  · unfold tubeHighWeightDen
    change denominator e (frequency σ (q*z)) t=
      (q:ℂ)^2*((e:ℂ)^2*(tubeNormFrequency (σ/q) z)^2+4*(highRad b p.2:ℂ))
    rw [hfreq,hd]
    unfold denominator
    push_cast
    field_simp [show (q:ℂ)≠0 by exact_mod_cast hq.ne']
    ring

/-- Actual change-of-variable Jacobian in the original g coordinate. -/
theorem tube_physical_gamma_jacobian {b τ t:ℝ} (hb:0<b) (hτ:0<τ) (ht:0<t) :
    HasDerivAt (fun g=>2*Real.sqrt (1+b*τ^2+2*b*τ*g))
      (4*b*τ/t) (gamma b τ t) := by
  have hG:=gamma_identity (t:=t) hb.ne' hτ.ne'
  have hrad:1+b*τ^2+2*b*τ*gamma b τ t=(t/2)^2 := by nlinarith
  have hpos:0<1+b*τ^2+2*b*τ*gamma b τ t := by rw [hrad]; positivity
  have hp:HasDerivAt (fun g:ℝ=>1+b*τ^2+2*b*τ*g) (2*b*τ) (gamma b τ t) := by
    convert ((hasDerivAt_id (gamma b τ t)).const_mul (2*b*τ)).const_add (1+b*τ^2) using 1 <;>
      first | rfl | ring
  convert (hp.sqrt hpos.ne').const_mul 2 using 1
  rw [hrad,Real.sqrt_sq (by positivity)]
  field_simp [ht.ne']
  ring

theorem tube_temporal_phase_exact {R q z:ℝ} (hR:0<R) :
    Complex.exp (frequency (1/R) (q*z)*(R:ℂ)) =
      Complex.exp 1 * Complex.exp (((R*q*z:ℝ):ℂ)*Complex.I) := by
  rw [←Complex.exp_add]
  congr 1
  unfold frequency
  push_cast
  field_simp [show (R:ℂ)≠0 by exact_mod_cast hR.ne']

/-- Exact low scalar normalization, including the physical kernel
prefactor and dt/dγ. The radial Jacobians are accounted separately;
the oscillation exp(iRqz) and q⁻¹ are precisely extracted here. -/
theorem tube_low_scalar_normalized_exact {e R q z t:ℝ}
    (hR:0<R) (hq:0<q) (hz:0<z) (ht:0<t) (j:ℕ) :
    let b:=shearB e
    let p:LowResidualPoint:=((1/R)/q,((q,gamma b (q*z) t),z))
    tubeWeight e (1/R) (q*z) t R j *
      (4*(Real.pi:ℂ)*(b:ℂ)*frequency (1/R) (q*z))^(-2:ℤ) *
      ((4*b*q*z/t:ℝ):ℂ) =
       (q:ℂ)⁻¹*Complex.exp (((R*q*z:ℝ):ℂ)*Complex.I)*tubeLowScalarNormalized e j p := by
  intro b p
  obtain ⟨hroot,hdelta,hden⟩:=tube_actual_low_scalar_geometry (e:=e) (σ:=1/R) hq hz ht
  have hs:=tube_normalized_frequency_exact (1/R) q z hq.ne'
  have hroot':lowRoot b p.2=t/2 := hroot.symm
  have he:Complex.exp (frequency (1/R) (q*z)*(R:ℂ))=
      Complex.exp 1*Complex.exp (((R*q*z:ℝ):ℂ)*Complex.I) := tube_temporal_phase_exact hR
  have hq':(q:ℂ)≠0:=by exact_mod_cast hq.ne'
  have hdelta' : delta b (frequency (1/R) (q*z)) t=tubeLowWeightDelta e p := hdelta
  have hden' : denominator e (frequency (1/R) (q*z)) t=tubeLowWeightDen e p := hden
  have hs' : frequency (1/R) (q*z)=(q:ℂ)*tubeNormFrequency p.1 p.2.2 := hs
  change (e:ℂ)*Complex.exp (frequency (1/R) (q*z)*(R:ℂ)) *
      (delta b (frequency (1/R) (q*z)) t)^((j:ℂ)/2) /
      ((Real.pi:ℂ)*denominator e (frequency (1/R) (q*z)) t) *
      (4*(Real.pi:ℂ)*(b:ℂ)*frequency (1/R) (q*z))^(-2:ℤ) *
      ((4*b*q*z/t:ℝ):ℂ) =
    (q:ℂ)⁻¹*Complex.exp (((R*q*z:ℝ):ℂ)*Complex.I)*
      ((e:ℂ)*Complex.exp 1*(tubeLowWeightDelta e p)^((j:ℂ)/2) /
        ((Real.pi:ℂ)*tubeLowWeightDen e p) *
        (4*(Real.pi:ℂ)*(b:ℂ)*tubeNormFrequency p.1 p.2.2)^(-2:ℤ) *
        ((2*b*p.2.2/lowRoot b p.2:ℝ):ℂ))
  rw [he,hdelta',hden',hroot']
  have hJ : ((4*b*q*z/t:ℝ):ℂ) =
      (q:ℂ)*((2*b*p.2.2/(t/2):ℝ):ℂ) := by
    change ((4*b*q*z/t:ℝ):ℂ)=(q:ℂ)*((2*b*z/(t/2):ℝ):ℂ)
    push_cast
    rw [div_div_eq_mul_div]
    ring
  rw [show 4*(Real.pi:ℂ)*(b:ℂ)*frequency (1/R) (q*z)=
      (q:ℂ)*(4*(Real.pi:ℂ)*(b:ℂ)*tubeNormFrequency p.1 p.2.2) by rw [hs']; ring,
    mul_zpow,hJ]
  have hScale : (q:ℂ)^(-2:ℤ)*(q:ℂ)=(q:ℂ)⁻¹ := by
    rw [zpow_neg,zpow_ofNat,pow_two,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hq',mul_one]
  calc
    _ = ((q:ℂ)^(-2:ℤ)*(q:ℂ))*Complex.exp (((R*q*z:ℝ):ℂ)*Complex.I)*
        ((e:ℂ)*Complex.exp 1*(tubeLowWeightDelta e p)^((j:ℂ)/2) /
          ((Real.pi:ℂ)*tubeLowWeightDen e p) *
          (4*(Real.pi:ℂ)*(b:ℂ)*tubeNormFrequency p.1 p.2.2)^(-2:ℤ) *
          ((2*b*p.2.2/(t/2):ℝ):ℂ)) := by ring
    _ = _ := by rw [hScale]

/-- Exact high scalar normalization, including the principal Δ power.
The q^(j/2) and q⁻⁴ are displayed independently to avoid selecting a
different complex branch. For q>0 their product has the intended
real exponent j/2−4. -/
theorem tube_high_scalar_normalized_exact {e R q z t:ℝ}
    (hR:0<R) (hq:0<q) (hz:0<z) (ht:0<t) (j:ℕ) :
    let b:=shearB e
    let p:HighResidualPoint:=(((1/R)/q,(1/R)*q),((1/q,gamma b (q*z) t),z))
    tubeWeight e (1/R) (q*z) t R j *
      (4*(Real.pi:ℂ)*(b:ℂ)*frequency (1/R) (q*z))^(-2:ℤ) *
      ((4*b*q*z/t:ℝ):ℂ) =
       (q:ℂ)^((j:ℂ)/2)/(q:ℂ)^4*
       Complex.exp (((R*q*z:ℝ):ℂ)*Complex.I)*tubeHighScalarNormalized e j p := by
  intro b p
  obtain ⟨hroot,hdelta,hden⟩:=tube_actual_high_scalar_geometry (e:=e) (σ:=1/R) hq hz ht
  have hs:=tube_normalized_frequency_exact (1/R) q z hq.ne'
  have hroot':highRoot b p.2=t/(2*q) := hroot.symm
  have he:Complex.exp (frequency (1/R) (q*z)*(R:ℂ))=
      Complex.exp 1*Complex.exp (((R*q*z:ℝ):ℂ)*Complex.I) := tube_temporal_phase_exact hR
  have hdelta' : delta b (frequency (1/R) (q*z)) t=(q:ℂ)*tubeHighWeightDelta e p := hdelta
  have hden' : denominator e (frequency (1/R) (q*z)) t=(q:ℂ)^2*tubeHighWeightDen e p := hden
  have hs' : frequency (1/R) (q*z)=(q:ℂ)*tubeNormFrequency p.1.1 p.2.2 := hs
  change (e:ℂ)*Complex.exp (frequency (1/R) (q*z)*(R:ℂ)) *
      (delta b (frequency (1/R) (q*z)) t)^((j:ℂ)/2) /
      ((Real.pi:ℂ)*denominator e (frequency (1/R) (q*z)) t) *
      (4*(Real.pi:ℂ)*(b:ℂ)*frequency (1/R) (q*z))^(-2:ℤ) *
      ((4*b*q*z/t:ℝ):ℂ) =
    (q:ℂ)^((j:ℂ)/2)/(q:ℂ)^4*Complex.exp (((R*q*z:ℝ):ℂ)*Complex.I)*
      ((e:ℂ)*Complex.exp 1*(tubeHighWeightDelta e p)^((j:ℂ)/2) /
        ((Real.pi:ℂ)*tubeHighWeightDen e p) *
        (4*(Real.pi:ℂ)*(b:ℂ)*tubeNormFrequency p.1.1 p.2.2)^(-2:ℤ) *
        ((2*b*p.2.2/highRoot b p.2:ℝ):ℂ))
  rw [he,hdelta',hden',hroot',Complex.ofReal_mul_cpow hq.le]
  have hJ : ((4*b*q*z/t:ℝ):ℂ)=((2*b*p.2.2/(t/(2*q)):ℝ):ℂ) := by
    change ((4*b*q*z/t:ℝ):ℂ)=((2*b*z/(t/(2*q)):ℝ):ℂ)
    push_cast
    rw [div_div_eq_mul_div]
    ring
  rw [show 4*(Real.pi:ℂ)*(b:ℂ)*frequency (1/R) (q*z)=
      (q:ℂ)*(4*(Real.pi:ℂ)*(b:ℂ)*tubeNormFrequency p.1.1 p.2.2) by rw [hs']; ring,
    mul_zpow,hJ]
  have hScale : ((q:ℂ)^2)⁻¹*(q:ℂ)^(-2:ℤ)=((q:ℂ)^4)⁻¹ := by
    rw [zpow_neg,zpow_ofNat,←mul_inv_rev]
    congr 1
    ring
  calc
    _ = ((q:ℂ)^((j:ℂ)/2)*(((q:ℂ)^2)⁻¹*(q:ℂ)^(-2:ℤ)))*
        Complex.exp (((R*q*z:ℝ):ℂ)*Complex.I)*
        ((e:ℂ)*Complex.exp 1*(tubeHighWeightDelta e p)^((j:ℂ)/2) /
          ((Real.pi:ℂ)*tubeHighWeightDen e p) *
          (4*(Real.pi:ℂ)*(b:ℂ)*tubeNormFrequency p.1.1 p.2.2)^(-2:ℤ) *
          ((2*b*p.2.2/(t/(2*q)):ℝ):ℂ)) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = _ := by simp only [hScale,div_eq_mul_inv]

def tubeLowScalarDomain (e:ℝ) : Set LowResidualPoint :=
  {p | p.2∈normalizedDomain (shearB e) ∧
    tubeLowWeightDelta e p∈Complex.slitPlane ∧ tubeLowWeightDen e p≠0}

def tubeHighScalarDomain (e:ℝ) : Set HighResidualPoint :=
  {p | p.2∈normalizedDomain (shearB e) ∧
    tubeHighWeightDelta e p∈Complex.slitPlane ∧ tubeHighWeightDen e p≠0}

theorem tubeLowWeightDelta_smooth (e:ℝ) : ContDiff ℝ ∞ (tubeLowWeightDelta e) := by
  have hQ : ContDiff ℝ ∞ (fun p:LowResidualPoint=>(p.2.1.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun p:LowResidualPoint=>p.2.1.1) by fun_prop)
  have hS : ContDiff ℝ ∞ (fun p:LowResidualPoint=>tubeNormFrequency p.1 p.2.2) := by
    unfold tubeNormFrequency frequency
    exact (Complex.ofRealCLM.contDiff.comp
        (show ContDiff ℝ ∞ (fun p:LowResidualPoint=>p.1) by fun_prop)).add
      ((Complex.ofRealCLM.contDiff.comp
        (show ContDiff ℝ ∞ (fun p:LowResidualPoint=>p.2.2) by fun_prop)).mul contDiff_const)
  have hRad : ContDiff ℝ ∞ (fun p:LowResidualPoint=>(lowRad (shearB e) p.2:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun p:LowResidualPoint=>lowRad (shearB e) p.2) by unfold lowRad; fun_prop)
  change ContDiff ℝ ∞ (fun p:LowResidualPoint =>
    (1+(p.2.1.1:ℂ)*tubeNormFrequency p.1 p.2.2)*
      (1+(shearB e:ℂ)*(p.2.1.1:ℂ)*tubeNormFrequency p.1 p.2.2)+
        (lowRad (shearB e) p.2:ℂ))
  exact ((contDiff_const.add (hQ.mul hS)).mul
    (contDiff_const.add ((contDiff_const.mul hQ).mul hS))).add hRad

theorem tubeLowWeightDen_smooth (e:ℝ) : ContDiff ℝ ∞ (tubeLowWeightDen e) := by
  have hQ : ContDiff ℝ ∞ (fun p:LowResidualPoint=>(p.2.1.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun p:LowResidualPoint=>p.2.1.1) by fun_prop)
  have hS : ContDiff ℝ ∞ (fun p:LowResidualPoint=>tubeNormFrequency p.1 p.2.2) := by
    unfold tubeNormFrequency frequency
    exact (Complex.ofRealCLM.contDiff.comp
        (show ContDiff ℝ ∞ (fun p:LowResidualPoint=>p.1) by fun_prop)).add
      ((Complex.ofRealCLM.contDiff.comp
        (show ContDiff ℝ ∞ (fun p:LowResidualPoint=>p.2.2) by fun_prop)).mul contDiff_const)
  have hRad : ContDiff ℝ ∞ (fun p:LowResidualPoint=>(lowRad (shearB e) p.2:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun p:LowResidualPoint=>lowRad (shearB e) p.2) by unfold lowRad; fun_prop)
  change ContDiff ℝ ∞ (fun p:LowResidualPoint =>
    (e:ℂ)^2*(p.2.1.1:ℂ)^2*(tubeNormFrequency p.1 p.2.2)^2+
      4*(lowRad (shearB e) p.2:ℂ))
  exact ((contDiff_const.mul (hQ.pow 2)).mul (hS.pow 2)).add (contDiff_const.mul hRad)

theorem tubeHighWeightDelta_smooth (e:ℝ) : ContDiff ℝ ∞ (tubeHighWeightDelta e) := by
  let f : HighResidualPoint → ℝ := fun p =>
    2*p.2.1.1+(1+shearB e)*p.1.1+
      shearB e*(p.1.2*p.2.1.1)*p.1.1+2*shearB e*p.2.2*p.2.1.2
  let g : HighResidualPoint → ℝ := fun p =>
    p.2.2*(1+shearB e+2*shearB e*(p.1.2*p.2.1.1))
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  change ContDiff ℝ ∞ (fun p => (f p:ℂ)+(g p:ℂ)*Complex.I)
  exact (Complex.ofRealCLM.contDiff.comp hf).add
    ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)

theorem tubeHighWeightDen_smooth (e:ℝ) : ContDiff ℝ ∞ (tubeHighWeightDen e) := by
  have hS : ContDiff ℝ ∞ (fun p:HighResidualPoint=>tubeNormFrequency p.1.1 p.2.2) := by
    unfold tubeNormFrequency frequency
    exact (Complex.ofRealCLM.contDiff.comp
        (show ContDiff ℝ ∞ (fun p:HighResidualPoint=>p.1.1) by fun_prop)).add
      ((Complex.ofRealCLM.contDiff.comp
        (show ContDiff ℝ ∞ (fun p:HighResidualPoint=>p.2.2) by fun_prop)).mul contDiff_const)
  have hRad : ContDiff ℝ ∞ (fun p:HighResidualPoint=>(highRad (shearB e) p.2:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun p:HighResidualPoint=>highRad (shearB e) p.2) by unfold highRad; fun_prop)
  change ContDiff ℝ ∞ (fun p:HighResidualPoint =>
    (e:ℂ)^2*(tubeNormFrequency p.1.1 p.2.2)^2+4*(highRad (shearB e) p.2:ℂ))
  exact (contDiff_const.mul (hS.pow 2)).add (contDiff_const.mul hRad)

theorem tubeLowScalarDomain_open (e:ℝ) : IsOpen (tubeLowScalarDomain e) := by
  change IsOpen ((Prod.snd ⁻¹' normalizedDomain (shearB e)) ∩
    ((tubeLowWeightDelta e ⁻¹' Complex.slitPlane) ∩ {p | tubeLowWeightDen e p≠0}))
  exact ((normalizedDomain_open _).preimage continuous_snd).inter
    (((Complex.isOpen_slitPlane).preimage (tubeLowWeightDelta_smooth e).continuous).inter
      (isOpen_ne_fun (tubeLowWeightDen_smooth e).continuous continuous_const))

theorem tubeHighScalarDomain_open (e:ℝ) : IsOpen (tubeHighScalarDomain e) := by
  change IsOpen ((Prod.snd ⁻¹' normalizedDomain (shearB e)) ∩
    ((tubeHighWeightDelta e ⁻¹' Complex.slitPlane) ∩ {p | tubeHighWeightDen e p≠0}))
  exact ((normalizedDomain_open _).preimage continuous_snd).inter
    (((Complex.isOpen_slitPlane).preimage (tubeHighWeightDelta_smooth e).continuous).inter
      (isOpen_ne_fun (tubeHighWeightDen_smooth e).continuous continuous_const))

theorem tube_cpow_smoothAt {w:ℂ} (hw:w∈Complex.slitPlane) (j:ℕ) :
    ContDiffAt ℝ ∞ (fun z:ℂ=>z^((j:ℂ)/2)) w := by
  have ha:AnalyticAt ℂ (fun z:ℂ=>z^((j:ℂ)/2)) w :=
    analyticAt_id.cpow analyticAt_const hw
  exact (ha.contDiffAt (n:=∞)).restrict_scalars ℝ

theorem tubeLowScalarNormalized_smooth (e:ℝ) (j:ℕ):
    ContDiffOn ℝ ∞ (tubeLowScalarNormalized e j) (tubeLowScalarDomain e) := by
  intro p hp
  have hb:0<shearB e := by unfold shearB; positivity
  have hZ:0<p.2.2 := hp.1.1
  have hRad:0<lowRad (shearB e) p.2 := hp.1.2.1
  have hroot:ContDiffAt ℝ ∞ (fun w:LowResidualPoint=>lowRoot (shearB e) w.2) p := by
    have hRadAt : ContDiffAt ℝ ∞ (fun w:LowResidualPoint=>lowRad (shearB e) w.2) p := by
      unfold lowRad
      fun_prop
    exact hRadAt.sqrt hRad.ne'
  have hr0:lowRoot (shearB e) p.2≠0 := Real.sqrt_pos.2 hRad |>.ne'
  have hSglobal : ContDiff ℝ ∞ (fun p:LowResidualPoint=>tubeNormFrequency p.1 p.2.2) := by
    unfold tubeNormFrequency frequency
    exact (Complex.ofRealCLM.contDiff.comp
        (show ContDiff ℝ ∞ (fun p:LowResidualPoint=>p.1) by fun_prop)).add
      ((Complex.ofRealCLM.contDiff.comp
        (show ContDiff ℝ ∞ (fun p:LowResidualPoint=>p.2.2) by fun_prop)).mul contDiff_const)
  have hS:ContDiffAt ℝ ∞ (fun w:LowResidualPoint=>tubeNormFrequency w.1 w.2.2) p := hSglobal.contDiffAt
  have hS0:tubeNormFrequency p.1 p.2.2≠0 := by
    intro he
    have h:=congrArg Complex.im he
    simp [tubeNormFrequency,frequency,Complex.mul_im] at h
    exact hZ.ne' h
  have hPow:ContDiffAt ℝ ∞ (fun w=>tubeLowWeightDelta e w^((j:ℂ)/2)) p :=
    (tube_cpow_smoothAt hp.2.1 j).comp p (tubeLowWeightDelta_smooth e).contDiffAt
  have hDen:ContDiffAt ℝ ∞ (fun w=>(Real.pi:ℂ)*tubeLowWeightDen e w) p :=
    contDiffAt_const.mul (tubeLowWeightDen_smooth e).contDiffAt
  have hDen0:(Real.pi:ℂ)*tubeLowWeightDen e p≠0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hp.2.2
  have hPref:ContDiffAt ℝ ∞
      (fun w:LowResidualPoint=>4*(Real.pi:ℂ)*(shearB e:ℂ)*tubeNormFrequency w.1 w.2.2) p :=
    contDiffAt_const.mul hS
  have hPref0:(4:ℂ)*(Real.pi:ℂ)*(shearB e:ℂ)*tubeNormFrequency p.1 p.2.2≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (by exact_mod_cast Real.pi_ne_zero)) (by exact_mod_cast hb.ne')) hS0
  have hJac:ContDiffAt ℝ ∞ (fun w:LowResidualPoint=>(2*shearB e*w.2.2/lowRoot (shearB e) w.2:ℝ)) p :=
    (show ContDiffAt ℝ ∞ (fun w:LowResidualPoint=>2*shearB e*w.2.2) p by fun_prop).div hroot hr0
  have hNumer : ContDiffAt ℝ ∞
      (fun w:LowResidualPoint=>(e:ℂ)*Complex.exp 1*tubeLowWeightDelta e w^((j:ℂ)/2)) p :=
    contDiffAt_const.mul hPow
  have hJacC : ContDiffAt ℝ ∞
      (fun w:LowResidualPoint=>((2*shearB e*w.2.2/lowRoot (shearB e) w.2:ℝ):ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hJac
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ ∞ (fun w:LowResidualPoint =>
    (e:ℂ)*Complex.exp 1*(tubeLowWeightDelta e w)^((j:ℂ)/2)/
      ((Real.pi:ℂ)*tubeLowWeightDen e w)*
    (4*(Real.pi:ℂ)*(shearB e:ℂ)*tubeNormFrequency w.1 w.2.2)^(-2:ℤ)*
    ((2*shearB e*w.2.2/lowRoot (shearB e) w.2:ℝ):ℂ)) p
  simp only [zpow_neg,zpow_ofNat,div_eq_mul_inv]
  exact (((hNumer.mul (hDen.inv hDen0)).mul
    ((hPref.pow 2).inv (pow_ne_zero _ hPref0))).mul hJacC)

theorem tubeHighScalarNormalized_smooth (e:ℝ) (j:ℕ):
    ContDiffOn ℝ ∞ (tubeHighScalarNormalized e j) (tubeHighScalarDomain e) := by
  intro p hp
  have hb:0<shearB e := by unfold shearB; positivity
  have hZ:0<p.2.2 := hp.1.1
  have hRad:0<highRad (shearB e) p.2 := hp.1.2.2.2.1
  have hroot:ContDiffAt ℝ ∞ (fun w:HighResidualPoint=>highRoot (shearB e) w.2) p := by
    have hRadAt : ContDiffAt ℝ ∞ (fun w:HighResidualPoint=>highRad (shearB e) w.2) p := by
      unfold highRad
      fun_prop
    exact hRadAt.sqrt hRad.ne'
  have hr0:highRoot (shearB e) p.2≠0 := Real.sqrt_pos.2 hRad |>.ne'
  have hSglobal : ContDiff ℝ ∞ (fun p:HighResidualPoint=>tubeNormFrequency p.1.1 p.2.2) := by
    unfold tubeNormFrequency frequency
    exact (Complex.ofRealCLM.contDiff.comp
        (show ContDiff ℝ ∞ (fun p:HighResidualPoint=>p.1.1) by fun_prop)).add
      ((Complex.ofRealCLM.contDiff.comp
        (show ContDiff ℝ ∞ (fun p:HighResidualPoint=>p.2.2) by fun_prop)).mul contDiff_const)
  have hS:ContDiffAt ℝ ∞ (fun w:HighResidualPoint=>tubeNormFrequency w.1.1 w.2.2) p := hSglobal.contDiffAt
  have hS0:tubeNormFrequency p.1.1 p.2.2≠0 := by
    intro he
    have h:=congrArg Complex.im he
    simp [tubeNormFrequency,frequency,Complex.mul_im] at h
    exact hZ.ne' h
  have hPow:ContDiffAt ℝ ∞ (fun w=>tubeHighWeightDelta e w^((j:ℂ)/2)) p :=
    (tube_cpow_smoothAt hp.2.1 j).comp p (tubeHighWeightDelta_smooth e).contDiffAt
  have hDen:ContDiffAt ℝ ∞ (fun w=>(Real.pi:ℂ)*tubeHighWeightDen e w) p :=
    contDiffAt_const.mul (tubeHighWeightDen_smooth e).contDiffAt
  have hDen0:(Real.pi:ℂ)*tubeHighWeightDen e p≠0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hp.2.2
  have hPref:ContDiffAt ℝ ∞
      (fun w:HighResidualPoint=>4*(Real.pi:ℂ)*(shearB e:ℂ)*tubeNormFrequency w.1.1 w.2.2) p :=
    contDiffAt_const.mul hS
  have hPref0:(4:ℂ)*(Real.pi:ℂ)*(shearB e:ℂ)*tubeNormFrequency p.1.1 p.2.2≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (by exact_mod_cast Real.pi_ne_zero)) (by exact_mod_cast hb.ne')) hS0
  have hJac:ContDiffAt ℝ ∞ (fun w:HighResidualPoint=>(2*shearB e*w.2.2/highRoot (shearB e) w.2:ℝ)) p :=
    (show ContDiffAt ℝ ∞ (fun w:HighResidualPoint=>2*shearB e*w.2.2) p by fun_prop).div hroot hr0
  have hNumer : ContDiffAt ℝ ∞
      (fun w:HighResidualPoint=>(e:ℂ)*Complex.exp 1*tubeHighWeightDelta e w^((j:ℂ)/2)) p :=
    contDiffAt_const.mul hPow
  have hJacC : ContDiffAt ℝ ∞
      (fun w:HighResidualPoint=>((2*shearB e*w.2.2/highRoot (shearB e) w.2:ℝ):ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hJac
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ ∞ (fun w:HighResidualPoint =>
    (e:ℂ)*Complex.exp 1*(tubeHighWeightDelta e w)^((j:ℂ)/2)/
      ((Real.pi:ℂ)*tubeHighWeightDen e w)*
    (4*(Real.pi:ℂ)*(shearB e:ℂ)*tubeNormFrequency w.1.1 w.2.2)^(-2:ℤ)*
    ((2*shearB e*w.2.2/highRoot (shearB e) w.2:ℝ):ℂ)) p
  simp only [zpow_neg,zpow_ofNat,div_eq_mul_inv]
  exact (((hNumer.mul (hDen.inv hDen0)).mul
    ((hPref.pow 2).inv (pow_ne_zero _ hPref0))).mul hJacC)

/-- At retained actual positive-frequency tube points, the branch and
denominator conditions are physical facts from the original scalar
bound. The remaining normalized-radical membership is precisely the
small fixed angular/dyadic chart condition. -/
theorem tubeLowScalarDomain_actual {e σ q z t:ℝ}
    (hσ:0≤σ) (hσ':σ≤1) (hq:0<q) (hz:0<z)
    (ht:|t-center (shearB e) (q*z)|≤1/(16*shearB e))
    (hBand:((q,gamma (shearB e) (q*z) t),z)∈normalizedDomain (shearB e)) :
    (σ/q,((q,gamma (shearB e) (q*z) t),z))∈tubeLowScalarDomain e := by
  have hτ:0<q*z := by positivity
  have hb:0<shearB e := by unfold shearB; positivity
  obtain ⟨ht0,hden,_,_⟩:=tube_scalar_bounds hσ hσ' hτ.le ht
  obtain ⟨_,hd,he⟩:=tube_actual_low_scalar_geometry (σ:=σ) hq hz ht0
  refine ⟨hBand,?_,?_⟩
  · rw [←hd]
    exact Or.inr (by rw [delta_im]; positivity)
  · rw [←he]
    intro hz'
    rw [hz',norm_zero] at hden
    have h:0<(1+q*z)^2:=by positivity
    linarith

theorem tubeHighScalarDomain_actual {e σ q z t:ℝ}
    (hσ:0≤σ) (hσ':σ≤1) (hq:0<q) (hz:0<z)
    (ht:|t-center (shearB e) (q*z)|≤1/(16*shearB e))
    (hBand:((1/q,gamma (shearB e) (q*z) t),z)∈normalizedDomain (shearB e)) :
    ((σ/q,σ*q),((1/q,gamma (shearB e) (q*z) t),z))∈tubeHighScalarDomain e := by
  have hτ:0<q*z := by positivity
  have hb:0<shearB e := by unfold shearB; positivity
  obtain ⟨ht0,hden,_,_⟩:=tube_scalar_bounds hσ hσ' hτ.le ht
  obtain ⟨_,hd,he⟩:=tube_actual_high_scalar_geometry (σ:=σ) hq hz ht0
  refine ⟨hBand,?_,?_⟩
  · apply Or.inr
    intro hz'
    have h:=congrArg Complex.im hd
    rw [delta_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      hz',mul_zero,zero_mul,add_zero] at h
    have hp:0<q*z*(1+shearB e+2*shearB e*σ):=by positivity
    linarith
  · intro hz'
    rw [he,hz',mul_zero,norm_zero] at hden
    have h:0<(1+q*z)^2:=by positivity
    linarith

theorem tube_compact_scalar_jets {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U K:Set E} (hU:IsOpen U) (hK:IsCompact K) (hKU:K⊆U) {f:E→ℂ}
    (hf:ContDiffOn ℝ ∞ f U) (n:ℕ) :
    ∃ C:ℝ,0<C ∧ ∀x∈K,‖iteratedFDeriv ℝ n f x‖≤C := by
  have hc:ContinuousOn (iteratedFDeriv ℝ n f) K := by
    apply ((hf.continuousOn_iteratedFDerivWithin (m:=n) (by simp) hU.uniqueDiffOn).mono hKU).congr
    intro x hx
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hf.of_le (by simp)).contDiffAt (hU.mem_nhds (hKU hx))) (hKU hx)).symm
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hc
  exact ⟨1+|C|,by positivity,fun x hx=>(hC x hx).trans (by linarith [le_abs_self C])⟩

theorem tubeLowNormalized_all_jets (e:ℝ) (j n:ℕ) {K:Set LowResidualPoint}
    (hK:IsCompact K) (hsub:K⊆tubeLowScalarDomain e) :
    ∃ C:ℝ,0<C ∧ ∀p∈K,‖iteratedFDeriv ℝ n (tubeLowScalarNormalized e j) p‖≤C :=
  tube_compact_scalar_jets (tubeLowScalarDomain_open e) hK hsub (tubeLowScalarNormalized_smooth e j) n

theorem tubeHighNormalized_all_jets (e:ℝ) (j n:ℕ) {K:Set HighResidualPoint}
    (hK:IsCompact K) (hsub:K⊆tubeHighScalarDomain e) :
    ∃ C:ℝ,0<C ∧ ∀p∈K,‖iteratedFDeriv ℝ n (tubeHighScalarNormalized e j) p‖≤C :=
  tube_compact_scalar_jets (tubeHighScalarDomain_open e) hK hsub (tubeHighScalarNormalized_smooth e j) n

#print axioms tubeLowScalarDomain_actual
#print axioms tubeHighScalarDomain_actual
#print axioms tubeLowNormalized_all_jets
#print axioms tubeHighNormalized_all_jets
#print axioms tube_actual_low_scalar_geometry
#print axioms tube_actual_high_scalar_geometry
#print axioms tube_physical_gamma_jacobian
#print axioms tube_temporal_phase_exact
#print axioms tube_low_scalar_normalized_exact
#print axioms tube_high_scalar_normalized_exact
end Wigner.Opposing.Tube
