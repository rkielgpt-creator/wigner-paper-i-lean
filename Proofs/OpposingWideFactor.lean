module
public import OpposingWideCutoff

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set Flandrin.OpposingCutoff.Small
open Flandrin.OpposingTemporal.Stationary.Low (shear_pos)

variable {e L c R q K z k l δ : ℝ} {χ : ℝ → ℝ} {j : ℕ}

theorem Setup.spectator_eq (s : Setup e L c R q K) (hu : K*q ≤ 1/4)
    (hz : z ∈ Icc (1/2:ℝ) 2) (hk : |k| ≤ 2) (j : ℕ) :
    spectator e j (key L c R q K,z,k) =
      (e:ℂ)*Complex.exp 1 * (delta (shearB e) (frequency (1/R) (q*z))
        (2+K*q*k))^((j:ℂ)/2) /
      ((π:ℂ)*denominator e (frequency (1/R) (q*z)) (2+K*q*k)) := by
  have hr := zero_lt_one.trans_le s.scale
  have hq := s.time
  obtain ⟨hd,hn⟩ := scalar_guard (show 0 ≤ 1/R by positivity) (s.small_time hz)
    (s.stamp_range hu hk)
  have he : (R*q)⁻¹*q = 1/R := by field_simp
  unfold spectator stamp freq key
  dsimp only
  rw [he,hd,hn]

theorem Setup.prefactor_eq (s : Setup e L c R q K) (hz : z ∈ Icc (1/2:ℝ) 2) (k : ℝ) :
    (4*(π:ℂ)*(shearB e:ℂ)*frequency (1/R) (q*z))^(-2:ℤ) =
      ((q:ℂ)^2)⁻¹ * prefactor e (key L c R q K,z,k) := by
  have hq := s.time
  have hr := zero_lt_one.trans_le s.scale
  have hs : 1/4 ≤ (frequency z (-(R*q)⁻¹)).re := by
    simpa [frequency] using (show 1/4 ≤ z by linarith only [hz.1])
  have hi : Complex.I*frequency z (-(R*q)⁻¹) = frequency (R*q)⁻¹ z := by
    unfold frequency
    rw [mul_add,mul_left_comm Complex.I _ Complex.I,Complex.I_mul_I]
    push_cast
    ring
  have hf : frequency (1/R) (q*z) = (q:ℂ)*frequency (R*q)⁻¹ z := by
    rw [show 1/R = q*(R*q)⁻¹ by field_simp]
    unfold frequency
    push_cast
    ring
  unfold prefactor key
  dsimp only
  rw [safe_eq hs,hi,hf,← mul_assoc,mul_comm _ (q:ℂ),mul_assoc,mul_zpow]
  simp only [zpow_neg,zpow_ofNat]

theorem Setup.pulled_zero (s : Setup e L c R q K) (hδ : δ ≤ 1/(16*shearB e))
    (hχ : ∀ x, δ < |x| → χ x = 0) (hu : ¬ K*q ≤ 1/4) (X Y : Four) :
    pulled e L R l c q K j χ X Y = 0 := by
  ext1 p
  change pulled e L R l c q K j χ X Y p = 0
  by_contra hn
  obtain ⟨hz,hk,_⟩ := s.pulled_window X Y p hn
  have ht : δ < |2+K*q*p.2-center (shearB e) (q*p.1)| :=
    lt_of_not_ge (fun h => hu (s.active hz hk hδ h))
  unfold pulled at hn
  rw [indicator_of_mem (Set.mem_of_indicator_ne_zero hn)] at hn
  exact hn (by simp only [wideKernel,hχ _ ht,Complex.ofReal_zero,mul_zero,zero_mul])

#print axioms Setup.spectator_eq
#print axioms Setup.prefactor_eq
#print axioms Setup.pulled_zero
end Wigner.Opposing.Tube.Wide
