module
public import OpposingTemporalByParts

@[expose] public section

/-!
Uniform stationary-phase bounds by repeated integration by parts, without
a Morse chart, an asymptotic expansion, or an annular partition. Coordinates
are scaled by the square root of the large parameter. The amplitude may grow
to order n-4 in the scaled variables. This allows up to two derivatives with
respect to an auxiliary parameter when n=8.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set

variable {S : Set Plane} {W : Plane → ℝ} {A B C K : ℝ} {n : ℕ}
    {f E : Scalar} {u v : Plane → ℝ}

theorem weight_integrable_bound {w : ℝ} {z : Plane}
    (hw : 1 ≤ w) (hg : 1 + ‖z‖ ≤ K*w) :
    w ^ (-4:ℤ) ≤ K^4 * ((1+z.1^2)⁻¹ * (1+z.2^2)⁻¹) := by
  have hs (x : ℝ) (hx : ‖x‖ ≤ ‖z‖) : 1+x^2 ≤ (K*w)^2 := by
    have ha : 1 + |x| ≤ K*w := (add_le_add_right hx 1).trans hg
    nlinarith [sq_le_sq₀ (show 0 ≤ 1+|x| by positivity)
      (show 0 ≤ K*w from (by positivity : (0:ℝ) ≤ 1 + |x|).trans ha) |>.mpr ha, sq_abs x, abs_nonneg x]
  have h := mul_le_mul (hs _ (norm_fst_le z)) (hs _ (norm_snd_le z))
    (by positivity) (by positivity)
  have hw' := lt_of_lt_of_le zero_lt_one hw
  rw [zpow_neg,zpow_ofNat,← mul_inv,← div_eq_mul_inv,inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact h.trans (le_of_eq (by ring))

theorem terminal_bound (hC : 0 ≤ C) (_hK : 0 ≤ K)
    (hw : ∀ z ∈ S, 1 ≤ W z) (hg : ∀ z ∈ S, 1 + ‖z‖ ≤ K * W z)
    (hE : ∀ z, ‖E z‖ = 1) (hf : Sym S W (-4) C 0 f) (ht : tsupport f ⊆ S) :
    ‖∫ z, E z * f z‖ ≤ C*K^4*(π*π) := by
  have hi : Integrable (fun z : Plane => C*K^4*((1+z.1^2)⁻¹*(1+z.2^2)⁻¹)) :=
    (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul _
  calc
    _ ≤ ∫ z : Plane, C*K^4*((1+z.1^2)⁻¹*(1+z.2^2)⁻¹) := by
      refine norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun z => ?_)
      rw [norm_mul,hE,one_mul,mul_assoc]
      by_cases hz : z ∈ S
      · exact (hf.bound z hz).trans
          (mul_le_mul_of_nonneg_left (weight_integrable_bound (hw z hz) (hg z hz)) hC)
      · have hfz : f z = 0 := by
          by_contra h
          exact hz (ht (subset_tsupport f h))
        rw [hfz,norm_zero]
        positivity
    _ = _ := by
      rw [integral_const_mul]
      change C*K^4 * (∫ z : Plane, (1+z.1^2)⁻¹*(1+z.2^2)⁻¹
        ∂(volume : Measure ℝ).prod volume) = _
      rw [integral_prod_mul (fun t : ℝ => (1+t^2)⁻¹) (fun t : ℝ => (1+t^2)⁻¹),
        integral_univ_inv_one_add_sq]

def stationaryCost (K B : ℝ) (n : ℕ) : ℝ := iterCost (fieldCost B n) n * K^4 * (π*π)

theorem stationaryCost.nonneg (hB : 0 ≤ B) (K : ℝ) (n : ℕ) : 0 ≤ stationaryCost K B n := by
  have hi := iterCost.nonneg (fieldCost.nonneg hB n) n
  unfold stationaryCost
  positivity

/-- The constants B and K measure scaled gradient regularity and the lower
growth of its norm, respectively. The amplitude support can be arbitrarily large. -/
theorem stationary_bound (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : Sym S (weight u v) 1 B n (component u))
    (hv : Sym S (weight u v) 1 B n (component v))
    (hg : ∀ z ∈ S, 1 + ‖z‖ ≤ K * weight u v z)
    (hE : Differentiable ℝ E) (hn : ∀ z, ‖E z‖ = 1)
    (h₁ : ∀ z, dir true E z = Complex.I * u z * E z)
    (h₂ : ∀ z, dir false E z = Complex.I * v z * E z)
    (hf : Sym S (weight u v) (n-4) C n f) (hs : HasCompactSupport f) (ht : tsupport f ⊆ S) :
    ‖∫ z, E z * f z‖ ≤ stationaryCost K B n * C := by
  have hw : ∀ z ∈ S, 1 ≤ weight u v z := fun z _ => weight.one_le _ _ z
  have hcE : ∀ i, Continuous (dir i E) := by
    rintro (_|_)
    · rw [show dir false E = fun z => Complex.I * v z * E z from funext h₂]
      exact (continuous_const.mul hv.cont).mul hE.continuous
    · rw [show dir true E = fun z => Complex.I * u z * E z from funext h₁]
      exact (continuous_const.mul hu.cont).mul hE.continuous
  have hX := oscillatoryField.bounded hB hu hv h₁ h₂
  obtain ⟨g,hg',htg,he⟩ := Field.iterate hX hw (fieldCost.nonneg hB n) hC hE hcE hf hs ht
  rw [show (n:ℤ)-4-n = -4 by ring] at hg'
  rw [he]
  exact (terminal_bound (mul_nonneg (iterCost.nonneg (fieldCost.nonneg hB n) n) hC)
    hK hw hg hn hg' htg).trans (le_of_eq (by unfold stationaryCost; ring))

#print axioms stationary_bound
end Flandrin.OpposingTemporal.Stationary
