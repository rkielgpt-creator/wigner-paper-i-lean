module
public import OpposingExtChart

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Ext
open Real Set MeasureTheory Flandrin.OpposingCutoff.Small Flandrin.OpposingShell
open Flandrin.OpposingTemporal.Stationary.Low
  (shear_pos actualShell actualFactors actualZ actualBump actualShell_eq)
open Flandrin.OpposingGlobal (tubeCoordinate)
open scoped Real ContDiff

def outer (L M q u : ℝ) : ℝ := 1-retainedCut (M*q*u/L)

variable {e L l c M q z u : ℝ} {j : ℕ} {χ : ℝ → ℝ} {X Y : Four}

theorem outer_unit (L M q u : ℝ) : outer L M q u ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (retained_cut_range _).2,sub_le_self _ (retained_cut_range _).1⟩

theorem Scale.mask_eq (s : Scale e L l c M q) (hz : 0 < z)
    (ht : 0 < center (shearB e) (q*z)+q*u) :
    mask e L l c M q (chart (shearB e) q (z,u)) =
    ((retainedTime M (q*z) * (outer L M q u * retainedCut (u/(c*z)) *
       retainedCut (q*z/l)) * retainedShell z:ℝ):ℂ) := by
  have hq := s.time
  have hM := zero_lt_one.trans_le s.large
  have hq' : 2*q ≤ 1/2 := by linarith only [s.q_small]
  have hc : 2*q*(3*c) ≤ l := by
    linarith only [mul_le_mul_of_nonneg_left s.cap hq.le,s.within]
  unfold mask
  rw [actualShell_eq s.large hq (by linarith) hq' hc s.small
    (by linarith only [s.cap]) (show 0 < (chart (shearB e) q (z,u)).1 from mul_pos hq hz) ht]
  unfold actualFactors tubeCoordinate chart
  dsimp only
  rw [abs_of_pos ht,add_sub_cancel_left,
    show q*u/(L*(1/M)) = M*q*u/L by simp only [div_eq_mul_inv,mul_inv,inv_inv,inv_one]; ring,
    show q*u/(c*(q*z)) = u/(c*z) by
      rw [show c*(q*z)=q*(c*z) by ring,mul_div_mul_left _ _ hq.ne'],
    mul_div_cancel_left₀ _ hq.ne']
  rfl

theorem Scale.pulled_support (s : Scale e L l c M q)
    (hne : pulled e L l c M q j χ X Y (z,u) ≠ 0) :
    z ∈ Icc (1/2:ℝ) 2 ∧ |u| ≤ 4*c ∧ (M*q)⁻¹ ≤ 4*c := by
  have h₀ : mask e L l c M q (chart (shearB e) q (z,u)) ≠ 0 := by
    intro h
    exact hne (by simp only [pulled,exteriorKernel,lowWeight,h,zero_mul])
  have hp : 0 < q*z ∧ 0 < center (shearB e) (q*z)+q*u := by
    by_contra hx
    apply h₀
    unfold mask actualShell
    split
    next h => exact (hx h).elim
    next => rfl
  have hq := s.time
  have hc := s.small
  have hM := zero_lt_one.trans_le s.large
  have hL := zero_lt_one.trans_le s.height
  have hz := pos_of_mul_pos_right hp.1 hq.le
  rw [s.mask_eq hz hp.2] at h₀
  have hs : retainedShell z ≠ 0 := fun h => h₀ (by rw [h,mul_zero,Complex.ofReal_zero])
  have hh := retained_shell_support _ hs
  rw [abs_of_pos hz] at hh
  have h₁ : retainedCut (u/(c*z)) ≠ 0 := fun h =>
    h₀ (by rw [h,mul_zero,zero_mul,mul_zero,zero_mul,Complex.ofReal_zero])
  have hv : |u/(c*z)| < 2 := lt_of_not_ge (fun h => h₁ (retained_cut_zero _ h))
  rw [abs_div,abs_of_pos (mul_pos hc hz),div_lt_iff₀ (by positivity)] at hv
  have hu : |u| ≤ 4*c := by linarith only [hv,mul_le_mul_of_nonneg_left hh.2 hc.le]
  have h₂ : outer L M q u ≠ 0 := fun h =>
    h₀ (by rw [h,zero_mul,zero_mul,mul_zero,zero_mul,Complex.ofReal_zero])
  have hd : 1 < |M*q*u/L| := lt_of_not_ge fun h =>
    h₂ (sub_eq_zero.mpr (retained_cut_one _ h).symm)
  rw [abs_div,abs_of_pos hL,abs_mul,abs_of_pos (mul_pos hM hq),lt_div_iff₀ hL] at hd
  refine ⟨hh,hu,le_trans ?_ hu⟩
  rw [← one_div,div_le_iff₀ (by positivity)]
  linarith only [hd,s.height]

#print axioms outer_unit
#print axioms Scale.mask_eq
#print axioms Scale.pulled_support
end Wigner.Opposing.Tube.Ext
