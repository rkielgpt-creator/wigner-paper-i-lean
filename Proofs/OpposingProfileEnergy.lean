module
public import OpposingLowSelectionProfile

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

/-- Restrict to positive energies by a smooth transition inside
the hole of each annular profile. -/
def positiveProfile (r : ℝ) (F : ℝ → ℝ) (x : ℝ) := smoothTransition (4*x/r^2) * F x

theorem positive_profile_smooth {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (r : ℝ) :
    ContDiff ℝ ∞ (positiveProfile r F) :=
  (smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun x : ℝ => 4*x/r^2) by fun_prop)).mul hF

theorem positive_profile_on {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    {F : ℝ → ℝ} (hF : ∀ y ∈ Icc (0:ℝ) (r^2/4), F y = 0) :
    positiveProfile r F x = F x := by
  unfold positiveProfile
  by_cases hu : x ≤ r^2/4
  · rw [hF x ⟨hx,hu⟩,mul_zero]
  rw [smoothTransition.one_of_one_le ((one_le_div (by positivity : 0 < r^2)).mpr
    (by linarith)),one_mul]

theorem positive_profile_support {r T x : ℝ} {F : ℝ → ℝ}
    (hl : ∀ y ∈ Icc (0:ℝ) (r^2/4), F y = 0)
    (hu : ∀ y, 2*T^2 ≤ y → F y = 0)
    (h : positiveProfile r F x ≠ 0) : x ∈ Icc (r^2/4) (2*T^2) := by
  have hx : 0 < x := by
    by_contra! he
    apply h
    rw [positiveProfile,smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) (sq_nonneg _)),zero_mul]
  have hf : F x ≠ 0 := fun he => h (by rw [positiveProfile,he,mul_zero])
  exact ⟨le_of_not_gt fun hn => hf (hl x ⟨hx.le,hn.le⟩),
    le_of_not_gt fun hn => hf (hu x hn.le)⟩

theorem profile_disk_on {T : ℝ} (hT : 0 < T) (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ T^2) :
    (diskMask T).fn x = 1 := by
  apply bump_one
  rw [abs_of_nonneg (by positivity : 0 ≤ x/T^2),div_le_one (by positivity)]
  exact hu

theorem profile_disk_off {T : ℝ} (hT : 0 < T) (x : ℝ) (hu : 2*T^2 ≤ x) :
    (diskMask T).fn x = 0 := by
  apply bump_zero
  exact ((le_div_iff₀ (by positivity : 0 < T^2)).mpr hu).trans (le_abs_self _)

#print axioms positive_profile_smooth
#print axioms positive_profile_on
#print axioms positive_profile_support
#print axioms profile_disk_on
#print axioms profile_disk_off
end Flandrin.OpposingTemporal.Stationary.Low
