module
public import OpposingCompRowDecay

@[expose] public section

/-! The reciprocal detuning factor offsets the length of the
Fourier interval on either side of the near band. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set FourierTransform Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {s : Params} {e a b c₂ d₂ C : ℝ} {j n : ℕ} {χ : ℝ → ℂ} {H : VAmplitude}
variable {i r k : ℤ}

theorem offBand_cost (hR : 0 < s.R) (hq : s.q = dyadic i) (hρ : s.rho = dyadic r)
    (hM : 1 ≤ s.M) (hC : 0 ≤ C) (hd : c₂ ≤ d₂) (k : ℤ) :
    √(s.R*4^r*(d₂-c₂)) * (√(4/dyadic (i+k)) *
      (√(inputScale s)/√s.R * (C/(s.rho*s.M^2)) * (√(dyadic k)*(√(1/2:ℝ))^k.natAbs))) ≤
      2*√(d₂-c₂)*C*(√(1/2:ℝ))^k.natAbs / s.M := by
  have hs := zero_lt_one.trans_le hM
  have hq' : 0 < s.q := hq.symm ▸ dyadic_pos _
  have hρ' : 0 < s.rho := hρ.symm ▸ dyadic_pos _
  have hin : 0 < inputScale s := by unfold inputScale; positivity
  have hk := dyadic_pos k
  have hx := sub_nonneg.mpr hd
  have he : (4:ℝ)^r = s.rho^2 := by
    rw [hρ,dyadic,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
    norm_num
  have ht : dyadic (i+k) = s.q * dyadic k := by
    rw [hq]; unfold dyadic; rw [zpow_add₀ (by norm_num)]
  rw [he,ht]
  let Y := 2*√(d₂-c₂)*C*(√(1/2:ℝ))^k.natAbs
  have hY : 0 ≤ Y := by unfold Y; positivity
  refine le_trans (b:=Y*√s.M/s.M^2) ?_ ?_
  · apply le_of_eq
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    unfold Y
    simp only [mul_pow,div_pow,sq_sqrt (by positivity : 0 ≤ s.R*s.rho^2*(d₂-c₂)),
      sq_sqrt (by positivity : 0 ≤ 4/(s.q*dyadic k)),sq_sqrt hin.le,sq_sqrt hR.le,
      sq_sqrt hk.le,sq_sqrt hx,sq_sqrt hs.le]
    unfold inputScale Params.M Params.lambda
    field_simp
    ring
  · have hm : √s.M ≤ s.M := (sqrt_le_iff.mpr ⟨hs.le,by nlinarith⟩)
    rw [div_le_div_iff₀ (by positivity) hs]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hY) hs.le).trans_eq
      (show Y*s.M*s.M = Y*s.M^2 by ring)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
