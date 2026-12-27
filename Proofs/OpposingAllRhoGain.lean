module
public import OpposingAllRhoGeometry

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Comparable

variable {x n v ρ ε L C : ℝ} {s : Params}

theorem gain_decrease (hn : 0 < n) (hx : 0 < x) (hv : 0 < v)
    (hr : ρ ∈ Icc v 1) : gain n x*v ≤ gain n (x*ρ) := by
  have h₀ := hv.trans_le hr.1
  have hl : x*ρ ≤ x := mul_le_of_le_one_right hx.le hr.2
  by_cases h : x ≤ n
  · rw [gain,ite_eq_left h,gain,ite_eq_left (hl.trans h),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr.1 hx.le) hn.le
  have h₁ : √(√(n/x)) ≤ 1 :=
    sqrt_le_one.mpr (sqrt_le_one.mpr ((div_le_one hx).mpr (le_of_not_ge h)))
  rw [gain,ite_eq_right h,gain]
  split
  · refine (mul_le_of_le_one_left hv.le h₁).trans ?_
    rw [le_div_iff₀ hn]
    exact mul_le_mul hr.1 (le_of_not_ge h) hn.le h₀.le |>.trans_eq (mul_comm _ _)
  · exact (mul_le_of_le_one_right (sqrt_nonneg _) (hr.1.trans hr.2)).trans
      (sqrt_le_sqrt (sqrt_le_sqrt (div_le_div_of_nonneg_left hn.le (mul_pos hx h₀) hl)))

theorem unit_gain (hs : Shell ε L s) (hε : ε ≤ 1) (hv : 0 < v) (h : v ≤ s.rho)
    (hn : 0 < n) (hC : 0 ≤ C) :
    C * gain n (unitParams s).kappa * min 1 (√(unitParams s).M) ≤
      (C/v^2) * gain n s.kappa * min 1 (√s.M) := by
  have ht := (unit_shell hs).kappa_pos
  have he := gain_decrease hn ht hv (show s.rho ∈ Icc v 1 from ⟨h,hs.rho_le⟩)
  have hx : (unitParams s).kappa*s.rho = s.kappa := by simp [unitParams,Params.kappa,Params.lambda]
  rw [hx] at he
  have h₁ := gain_nonneg hn ht
  have h₂ := gain_nonneg hn hs.kappa_pos
  have hu : v ≤ min 1 (√s.M) := by
    refine le_min (h.trans hs.rho_le) ?_
    exact h.trans (le_sqrt_of_sq_le
      (le_mul_of_one_le_left (sq_nonneg s.rho) (hs.valid hε).lambda))
  refine (mul_le_of_le_one_right (mul_nonneg hC h₁) (min_le_left _ _)).trans ?_
  have hy := mul_le_mul he hu hv.le h₂
  calc
    C * gain n (unitParams s).kappa =
      (C/v^2) * ((gain n (unitParams s).kappa*v)*v) := by field_simp
    _ ≤ (C/v^2) * (gain n s.kappa * min 1 (√s.M)) :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    _ = _ := by ring

#print axioms gain_decrease
#print axioms unit_gain

end Comparable
end Flandrin.OpposingTemporal.Stationary.Low
