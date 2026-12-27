module
public import OpposingProfileEnergy

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

variable {s T x : ℝ}

def profileStep (T x : ℝ) := (diskMask T).fn x - (diskMask T).fn (4*x)
def profileInput (T : ℝ) := positiveProfile T (profileStep T)
def profileOutput (s T : ℝ) := positiveProfile s (annularMask s T).fn

theorem profile_step_zero (hT : 0 < T) (x : ℝ) (hx : x ∈ Icc (0:ℝ) (T^2/4)) :
    profileStep T x = 0 := by
  rw [profileStep,profile_disk_on hT x hx.1 (by linarith [hx.2,sq_nonneg T]),
    profile_disk_on hT (4*x) (by linarith [hx.1]) (by linarith [hx.2]),sub_self]

theorem profile_annular_zero (hs : 0 < s) (T x : ℝ) (hx : x ∈ Icc (0:ℝ) (s^2/4)) :
    (annularMask s T).fn x = 0 := by
  change (diskMask T).fn x * (1-(diskMask (s/2)).fn x) = 0
  rw [profile_disk_on (half_pos hs) x hx.1 (by linarith [hx.2]),sub_self,mul_zero]

theorem profile_input_eq (hT : 0 < T) (hx : 0 ≤ x) :
    profileInput T x = profileStep T x :=
  positive_profile_on hT hx (profile_step_zero hT)

theorem profile_output_eq (hs : 0 < s) (T : ℝ) (hx : 0 ≤ x) :
    profileOutput s T x = (annularMask s T).fn x :=
  positive_profile_on hs hx (profile_annular_zero hs T)

theorem profile_input_support (hT : 0 < T) (h : profileInput T x ≠ 0) :
    x ∈ Icc (T^2/4) (2*T^2) := by
  refine positive_profile_support (profile_step_zero hT) ?_ h
  intro y hy
  rw [profileStep,profile_disk_off hT y hy,profile_disk_off hT (4*y)
    (by linarith [sq_nonneg T]),sub_self]

theorem profile_output_support (hs : 0 < s) (hT : 0 < T) (h : profileOutput s T x ≠ 0) :
    x ∈ Icc (s^2/4) (2*T^2) := by
  refine positive_profile_support (profile_annular_zero hs T) ?_ h
  intro y hy
  change (diskMask T).fn y * (1-(diskMask (s/2)).fn y) = 0
  rw [profile_disk_off hT y hy,zero_mul]

theorem profile_windows_smooth (s T : ℝ) :
    ContDiff ℝ ∞ (profileInput T) ∧ ContDiff ℝ ∞ (profileOutput s T) :=
  ⟨positive_profile_smooth ((diskMask T).smooth.sub ((diskMask T).smooth.comp
    (show ContDiff ℝ ∞ (fun x : ℝ => 4*x) by fun_prop))) T,
    positive_profile_smooth (annularMask s T).smooth s⟩

#print axioms profile_step_zero
#print axioms profile_annular_zero
#print axioms profile_input_eq
#print axioms profile_output_eq
#print axioms profile_input_support
#print axioms profile_output_support
#print axioms profile_windows_smooth
end Flandrin.OpposingTemporal.Stationary.Low
