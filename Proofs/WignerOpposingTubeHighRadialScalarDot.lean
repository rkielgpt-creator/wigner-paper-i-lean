module
public import WignerOpposingTubePhysicalScalarDot
public import OpposingLowScalar
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
@[expose] public section

/-! The high/intermediate physical band scalar after the actual angular
harmonic Jacobian. Reuse the author's exact normalized mixed coefficient
from OpposingLowScalar; it is algebraically valid on all three scales. -/
noncomputable section
namespace Wigner.Opposing.Tube
open scoped ContDiff
open Set
open Flandrin.OpposingTemporal.Stationary.Low (mix mix_ne)

abbrev TubeMixData := (ℝ × ℝ) × (ℝ × ℝ)

def tubeMixDen (p:TubeMixData) : ℂ := mix p.1.1 p.1.2 p.2.1 p.2.2

def tubeMixedReciprocal (p:TubeMixData) : ℂ :=
  -2*frequency p.1.1 p.2.1/(tubeMixDen p)

def tubeMixedDomain : Set TubeMixData := {p | tubeMixDen p≠0}

theorem tubeMixDen_smooth : ContDiff ℝ ∞ tubeMixDen := by
  have hA : ContDiff ℝ ∞ (fun p : TubeMixData => (p.1.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun p : TubeMixData => p.1.1) by fun_prop)
  have hV : ContDiff ℝ ∞ (fun p : TubeMixData => (p.1.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun p : TubeMixData => p.1.2) by fun_prop)
  have hZ : ContDiff ℝ ∞ (fun p : TubeMixData => (p.2.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun p : TubeMixData => p.2.1) by fun_prop)
  have hG : ContDiff ℝ ∞ (fun p : TubeMixData => (p.2.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun p : TubeMixData => p.2.2) by fun_prop)
  change ContDiff ℝ ∞ (fun p : TubeMixData =>
    (p.1.1 : ℂ)*(p.1.2 : ℂ)+2*Complex.I*(p.1.2 : ℂ)*(p.2.1 : ℂ)+
      2*(p.2.1 : ℂ)*(p.2.2 : ℂ))
  exact ((hA.mul hV).add ((contDiff_const.mul hV).mul hZ)).add
    ((contDiff_const.mul hZ).mul hG)
theorem tubeMixedDomain_open : IsOpen tubeMixedDomain :=
  isOpen_ne_fun tubeMixDen_smooth.continuous continuous_const

/-- The same actual mix used in the author low chart is nonzero on the
whole signed annulus, including the high normalized parameters. -/
theorem tubeMixedDomain_band {a v z g:ℝ}
    (ha:a∈Icc 0 1) (hv:v∈Icc 0 (1/8)) (hz:z∈Icc (1/2) 2)
    (hg:1/2≤|g|) : ((a,v),(z,g))∈tubeMixedDomain :=
  mix_ne ha hv hz hg

theorem tubeMixedReciprocal_smooth : ContDiffOn ℝ ∞ tubeMixedReciprocal tubeMixedDomain := by
  intro p hp
  have hSglobal : ContDiff ℝ ∞ (fun w : TubeMixData => frequency w.1.1 w.2.1) := by
    unfold frequency
    exact (Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun w : TubeMixData => w.1.1) by fun_prop)).add
      ((Complex.ofRealCLM.contDiff.comp
        (show ContDiff ℝ ∞ (fun w : TubeMixData => w.2.1) by fun_prop)).mul contDiff_const)
  have hNumer : ContDiffAt ℝ ∞ (fun w : TubeMixData => -2*frequency w.1.1 w.2.1) p :=
    contDiffAt_const.mul hSglobal.contDiffAt
  have hDen0 : tubeMixDen p ≠ 0 := hp
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ ∞ (fun w : TubeMixData =>
    -2*frequency w.1.1 w.2.1 / tubeMixDen w) p
  simp only [div_eq_mul_inv]
  exact hNumer.mul (tubeMixDen_smooth.contDiffAt.inv hDen0)

/-- Exact physical identity η/C, with signed γ=ηg, valid without
approximating the complex C by its purely imaginary leading term. -/
theorem tube_mixed_reciprocal_exact {b σ q z η g t:ℝ}
    (hb:0<b) (hq:0<q) (hz:0<z) (hη:0<η)
    (hg:gamma b (q*z) t=η*g) :
    (η:ℂ)/coeffC b (frequency σ (q*z)) t =
      tubeMixedReciprocal ((σ/q,σ/η),(z,g)) := by
  have hτ:0<q*z:=by positivity
  have hq':(q:ℂ)≠0:=by exact_mod_cast hq.ne'
  have hη':(η:ℂ)≠0:=by exact_mod_cast hη.ne'
  have hf:frequency σ (q*z)=(q:ℂ)*frequency (σ/q) z :=
    tube_normalized_frequency_exact σ q z hq.ne'
  have hf0:frequency (σ/q) z≠0:=by
    intro h
    have hi:=congrArg Complex.im h
    simp [frequency] at hi
    exact hz.ne' hi
  have hmix :
      (σ:ℂ)^2+2*Complex.I*(σ:ℂ)*((q*z:ℝ):ℂ)+
        2*((q*z:ℝ):ℂ)*(gamma b (q*z) t:ℂ) =
      (q:ℂ)*(η:ℂ)*tubeMixDen ((σ/q,σ/η),(z,g)) := by
    rw [hg]
    unfold tubeMixDen mix
    push_cast
    field_simp [hq',hη']
  rw [mixed_detuning_exact hb.ne' hτ.ne',hmix,hf]
  unfold tubeMixedReciprocal
  have hC: -((q:ℂ)*(η:ℂ)*tubeMixDen ((σ/q,σ/η),(z,g)))/
      (2*((q:ℂ)*frequency (σ/q) z)) =
      -((η:ℂ)*tubeMixDen ((σ/q,σ/η),(z,g)))/
      (2*frequency (σ/q) z) := by field_simp [hq',hf0]
  rw [hC]
  by_cases hd:tubeMixDen ((σ/q,σ/η),(z,g))=0
  · simp [hd]
  · field_simp [hη',hf0,hd]

/-- All band factors, including both the dτ and radial-unitary energy
Jacobian and the signed η/C. This is the exact λP factor in (6.6),
before the common angular area constant 2π². -/
theorem tube_high_radial_scalar_exact {e R q z t η g:ℝ}
    (hR:0<R) (hq:0<q) (hz:0<z) (ht:0<t) (hη:0<η)
    (hg:gamma (shearB e) (q*z) t=η*g) (j:ℕ) :
    let b:=shearB e
    let p:HighResidualPoint:=(((1/R)/q,(1/R)*q),((1/q,gamma b (q*z) t),z))
    tubeWeight e (1/R) (q*z) t R j *
      (4*(Real.pi:ℂ)*(b:ℂ)*frequency (1/R) (q*z))^(-2:ℤ) *
      ((4*b*q*z/t:ℝ):ℂ) * (q:ℂ) * ((R*q^2:ℝ):ℂ) *
      ((η:ℂ)/coeffC b (frequency (1/R) (q*z)) t) =
      ((R*q:ℝ):ℂ)*(q:ℂ)^((j:ℂ)/2)/(q:ℂ)^2*
      Complex.exp (((R*q*z:ℝ):ℂ)*Complex.I)*
      (tubeHighScalarNormalized e j p *
        tubeMixedReciprocal (((1/R)/q,(1/R)/η),(z,g))) := by
  intro b p
  have hb:0<b:=by dsimp [b,shearB]; positivity
  have hScalar :
      tubeWeight e (1/R) (q*z) t R j *
        (4*(Real.pi:ℂ)*(b:ℂ)*frequency (1/R) (q*z))^(-2:ℤ) *
        ((4*b*q*z/t:ℝ):ℂ) =
      (q:ℂ)^((j:ℂ)/2)/(q:ℂ)^4 *
        Complex.exp (((R*q*z:ℝ):ℂ)*Complex.I)*tubeHighScalarNormalized e j p :=
    tube_high_scalar_normalized_exact hR hq hz ht j
  have hMixed :
      (η:ℂ)/coeffC b (frequency (1/R) (q*z)) t =
        tubeMixedReciprocal (((1/R)/q,(1/R)/η),(z,g)) :=
    tube_mixed_reciprocal_exact hb hq hz hη hg
  have hq':(q:ℂ)≠0:=by exact_mod_cast hq.ne'
  have hScale :
      (q:ℂ)^((j:ℂ)/2)/(q:ℂ)^4 * (q:ℂ) * ((R*q^2:ℝ):ℂ) =
        ((R*q:ℝ):ℂ)*(q:ℂ)^((j:ℂ)/2)/(q:ℂ)^2 := by
    push_cast
    field_simp [hq'] <;> ring
  calc
    _ = ((q:ℂ)^((j:ℂ)/2)/(q:ℂ)^4 * (q:ℂ) * ((R*q^2:ℝ):ℂ)) *
        Complex.exp (((R*q*z:ℝ):ℂ)*Complex.I) *
          (tubeHighScalarNormalized e j p *
            tubeMixedReciprocal (((1/R)/q,(1/R)/η),(z,g))) := by
      rw [hScalar,hMixed]
      ac_rfl
    _ = _ := by rw [hScale]

#print axioms tubeMixedDomain_band
#print axioms tubeMixedReciprocal_smooth
#print axioms tube_mixed_reciprocal_exact
#print axioms tube_high_radial_scalar_exact
end Wigner.Opposing.Tube
