module
public import WignerOpposingTubeParameterizedFresnelDot
public import OpposingTemporalLocalAmplitude
public import OpposingTemporalLocalLemma
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section

/-! Join the actual compact inverse-Morse Fresnel amplitude to the
author's temporal Lemma 6.2 Packet. Coordinates are (w,z,t): input
energy w, temporal parameter z, output energy t. The original
oscillatory chirp is multiplied by sqrt |L|, leaving precisely a
|L|^{-1/2} factor OUTSIDE the temporal operator. The two directional
L² bounds below are exactly the verified high Morse Gaussian width
and derivative bounds; no already-integrated angular norm is assumed. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Metric Set
open Flandrin.OpposingTemporal.Stationary
open Flandrin.OpposingTemporal.Stationary.Local
open scoped ContDiff BigOperators Interval Topology

abbrev TubePacketCoord:=ℝ × (ℝ × ℝ)

theorem tube_joint_chirp_contDiff {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (H:E×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    {A B:ℝ} (hS:∀x v,v∉Icc A B→H (x,v)=0) (L:ℝ):
    ContDiff ℝ ∞ (tubeJointChirp H L) := by
  let F:E→ℝ→ℂ:=fun x v=>H (x,v)*tubeGaussianChirp (tubeFresnelB L) v
  have hF:ContDiff ℝ ∞ (Function.uncurry F):=tube_joint_chirp_smooth H hH L
  have hG:=ContDiff.parametric_integral (μ:=(volume:Measure ℝ))
    (k:=Icc A B) (s₀:=Icc A B) isCompact_Icc Subset.rfl measure_Icc_lt_top.ne hF
  have he:(fun x=>∫ v in Icc A B,F x v)=tubeJointChirp H L:=by
    funext x
    unfold tubeJointChirp F
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun v hv=>by rw [hS x v hv,zero_mul])
  rw [←he]
  exact hG

def tubeFresnelNormalizedAmplitude (H:TubePacketCoord×ℝ→ℂ) (L:ℝ)
    (z w t:ℝ):ℂ :=
  Real.sqrt |L| • tubeJointChirp H L (w,(z,t))

theorem tube_fresnel_normalization_exact (H:TubePacketCoord×ℝ→ℂ)
    {L:ℝ} (hL:L≠0) (z w t:ℝ):
    tubeJointChirp H L (w,(z,t)) =
      (Real.sqrt |L|)⁻¹ • tubeFresnelNormalizedAmplitude H L z w t := by
  unfold tubeFresnelNormalizedAmplitude
  rw [smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.2 (abs_pos.mpr hL)).ne',one_smul]

theorem tube_fresnel_normalized_smooth_support (H:TubePacketCoord×ℝ→ℂ)
    (hH:ContDiff ℝ ∞ H) {A B:ℝ}
    (hS:∀x v,v∉Icc A B→H (x,v)=0)
    {K:Set TubePacketCoord} (hK:IsCompact K)
    (hs:Function.support H⊆K×ˢ Icc A B) (L:ℝ):
    let F:=Function.uncurry (entry (tubeFresnelNormalizedAmplitude H L))
    ContDiff ℝ ∞ F ∧ tsupport F⊆K := by
  intro F
  have hsmooth:=tube_joint_chirp_contDiff H hH hS L
  have he:F=(fun x:TubePacketCoord=>Real.sqrt |L| • tubeJointChirp H L x):=rfl
  have hscalar : ContDiff ℝ ∞ (fun _ : TubePacketCoord => Real.sqrt |L|) := contDiff_const
  have hF:ContDiff ℝ ∞ F:=by rw [he]; exact hscalar.smul hsmooth
  have hSupp:Function.support F⊆K:=by
    intro x hx
    by_contra h
    have hzero(v:ℝ):H (x,v)=0:=by
      by_contra hn
      exact h (hs hn).1
    apply hx
    rw [he]
    unfold tubeJointChirp
    simp [hzero]
  exact ⟨hF,closure_minimal hSupp hK.isClosed⟩

/-- Actual compact normalized Fresnel amplitude gives the author
Amplitude and Packet with the exact same derivative loss p^k.
The input conditions are directional Gaussian-width L² estimates
on the original compact chart, including one extra angular
derivative. They are discharged by the native
morse_gaussian_full_L2/high_morse_fresnel_from_joint_jets route. -/
theorem tube_fresnel_amplitude_packet
    (H:TubePacketCoord×ℝ→ℂ) (hH:ContDiff ℝ ∞ H)
    {A B:ℝ} (hS:∀x v,v∉Icc A B→H (x,v)=0)
    {K:Set TubePacketCoord} (hK:IsCompact K) (hs:Function.support H⊆K×ˢ Icc A B)
    {a b c d z₀ z₁ p C L «λ»:ℝ}
    (hKI:K⊆Ioo a b×ˢ (Icc z₀ z₁×ˢ Ioo c d))
    (hab:a≤b) (hcd:c≤d) (hz:z₀≤z₁) (hp:1≤p) («hλ»:p^3≤«λ»)
    (hC:0≤C) (hL:L≠0)
    (h0:∀n≤10,∀x∈regionBox a b c d z₀ z₁,∀m:Fin n→TubePacketCoord,
      (∫ v:ℝ,‖tubeJointSlice H n x v m‖^2)≤(C*p^n*(∏ j,‖m j‖))^2/p)
    (h1:∀n≤10,∀x∈regionBox a b c d z₀ z₁,∀m:Fin n→TubePacketCoord,
      (∫ v:ℝ,‖deriv (fun w=>tubeJointSlice H n x w m) v‖^2)≤
        (C*p^n*(∏ j,‖m j‖))^2*p):
    let C':=Real.sqrt (2*Real.pi)*C*Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2))
    Amplitude a b c d z₀ z₁ C' p (tubeFresnelNormalizedAmplitude H L) ∧
      Packet a b c d z₀ z₁ C' «λ» p 1 (tubeFresnelNormalizedAmplitude H L):=by
  intro C'
  have hS0:=tube_fresnel_normalized_smooth_support H hH hS hK hs L
  have hSmooth:=tube_joint_chirp_contDiff H hH hS L
  let F:=Function.uncurry (entry (tubeFresnelNormalizedAmplitude H L))
  have he:F=(fun x:TubePacketCoord=>Real.sqrt |L| • tubeJointChirp H L x):=rfl
  have hL0 : 0 < |L| := abs_pos.mpr hL
  have hconst:Real.sqrt |L| *Real.sqrt (2*Real.pi/|L|)=Real.sqrt (2*Real.pi):=by
    rw [←Real.sqrt_mul (abs_nonneg L)]
    congr 1
    field_simp [hL0.ne'] <;> ring
  have hAmp:Amplitude a b c d z₀ z₁ C' p (tubeFresnelNormalizedAmplitude H L):=by
    refine ⟨by dsimp [C'];positivity,?_,?_,?_⟩
    · exact hS0.2.trans hKI
    · exact fun x hx=>hS0.1.contDiffAt
    · intro n hn x hx
      change ‖iteratedFDeriv ℝ n F x‖≤C'*p^n
      rw [he,iteratedFDeriv_const_smul_apply' ((hSmooth.of_le (by simp)).contDiffAt)]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      have hJ:=tube_joint_chirp_scaled_jets H hH hS (zero_lt_one.trans_le hp)
        (C:=C*p^n) (by positivity) hL n x (h0 n hn x hx) (h1 n hn x hx)
      calc
        _≤Real.sqrt |L| *(Real.sqrt (2*Real.pi/|L|)*
          ((C*p^n)*Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2)))):=
          mul_le_mul_of_nonneg_left hJ (Real.sqrt_nonneg _)
        _=C'*p^n:=by
          rw [show Real.sqrt |L| *(Real.sqrt (2*Real.pi/|L|)*
              ((C*p^n)*Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2))))=
              (Real.sqrt |L| *Real.sqrt (2*Real.pi/|L|))*
               ((C*p^n)*Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2))) by ring,hconst]
          dsimp [C']
          ring
  exact ⟨hAmp,hAmp.packet hab hcd hz hp «hλ» (by norm_num) (by norm_num)⟩

#print axioms tube_joint_chirp_contDiff
#print axioms tube_fresnel_normalization_exact
#print axioms tube_fresnel_normalized_smooth_support
#print axioms tube_fresnel_amplitude_packet
end Wigner.Opposing.Tube
