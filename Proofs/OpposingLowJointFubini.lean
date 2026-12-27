module
public import OpposingLowJointIntegrable

@[expose] public section

/-! The exact retained L² pairing as an integral against a scalar
kernel with the time integrations performed first. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingShell (Data)
open Flandrin.OpposingCutoff.Small (LowMask maskMeasure lowWeight)
open scoped Real ComplexConjugate
variable {M q T e d s : ℝ} {j ℓ : ℕ} {χ : ℝ → ℝ} {m : ℝ × ℝ → ℂ} {v f : Data ℝ}

def lowTimeKernel (e M q s T : ℝ) (j : ℕ) (χ : ℝ → ℝ) (m : ℝ × ℝ → ℂ) (ℓ : ℕ)
    (U V : ℝ) :=
  (∫ p, lowDensity e M j χ m ℓ p U V) * lowEnergyMask M q s T (U,V)

theorem lowJoint_fubini (hm : Measurable m)
    (hi : Integrable (lowJoint e M q s T j χ m ℓ v f) (lowJointMeasure m)) :
    retainedLowPair e M q s T 1 j χ m ℓ v f =
      ∫ U in Ioi (0:ℝ), ∫ V in Ioi (0:ℝ),
        lowTimeKernel e M q s T j χ m ℓ U V * (conj (v U)*f V) := by
  let F := lowJoint e M q s T j χ m ℓ v f
  let μ := (volume : Measure (ℝ × ℝ)).restrict (Function.support m)
  let ν := positiveVolume.prod positiveVolume
  change Integrable F (μ.prod ν) at hi
  have ha : retainedLowPair e M q s T 1 j χ m ℓ v f = ∫ p, ∫ w, F (p,w) ∂ν ∂μ := by
    unfold retainedLowPair maskMeasure
    refine (integral_subtype_comap (μ:=volume) (measurableSet_support hm)
      (fun p => lowWeight e M j χ m p * retainedScalarPair (shearB e) (1/M) p.1 p.2 1
        (lowEnergyMask M q s T) ℓ (retainedRescale 1 v) (retainedRescale 1 f))).trans ?_
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae] with p hp
    rw [integral_prod _ hp,retainedScalarPair,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with V
    simp only [F,lowJoint,lowDensity,lowEnergyMask,retainedRescale,Real.sqrt_one,
      Complex.ofReal_one,one_mul]
    ring
  rw [ha,← integral_prod _ hi,integral_prod_symm _ hi,integral_prod _ hi.integral_prod_right]
  apply integral_congr_ae
  filter_upwards with U
  apply integral_congr_ae
  filter_upwards with V
  change (∫ p in Function.support m, lowDensity e M j χ m ℓ p U V *
    (lowEnergyMask M q s T (U,V) * (conj (v U)*f V))) = _
  rw [integral_mul_const,lowTimeKernel,← mul_assoc]
  have hz : ∀ p ∉ Function.support m, lowDensity e M j χ m ℓ p U V = 0 := by
    intro p h
    simp [lowDensity,lowWeight,Function.notMem_support.mp h]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]

theorem retained_low_time_kernel (he : 0 < e) (hM : 1 ≤ M) (hq : 0 < q) (hq' : q ≤ 1)
    (hd : d ≤ 1) (hT : 0 < T) (hm : LowMask (paperB e) q d m)
    (hj : j ≤ 2) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)))
    (s : ℝ) (ℓ : ℕ) (v f : positiveEnergy) :
    retainedLowPair e M q s T 1 j χ m ℓ (v:Data ℝ) (f:Data ℝ) =
      ∫ U, conj ((v:Data ℝ) U) * energyAction (lowTimeKernel e M q s T j χ m ℓ)
        (f:Data ℝ) U := by
  rw [lowJoint_fubini hm.measurable
    (lowJoint_integrable he hM hq hq' hd hT hm hj hχ hs s ℓ v f)]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [positiveEnergy_ae v] with U hu
  by_cases hU : U ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem hU,energyAction,← integral_const_mul,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [positiveEnergy_ae f] with V hv
    by_cases hV : V ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem hV]
      ring
    rw [indicator_of_notMem hV,hv (not_lt.mp hV),mul_zero,mul_zero]
  rw [indicator_of_notMem hU,hu (not_lt.mp hU),map_zero,zero_mul]

end Wigner.Opposing.Tube
