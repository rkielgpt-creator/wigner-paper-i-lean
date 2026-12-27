module
public import EndpointViolation

@[expose] public section

/-! A shifted determinant obstruction at the critical strip width.
For sufficiently large k the shift exp(-k) itself is allowed. -/
noncomputable section
namespace Wigner.Strip.Endpoint
open Real MeasureTheory Filter Topology
open Wigner.Fock (disk)

theorem critical_shift_negative :
    ∀ᶠ k : ℕ in atTop,
      (gapEntry k 0 0 + exp (-(k:ℝ))) * (gapEntry k k k + exp (-(k:ℝ))) <
        gapEntry k 0 k ^ 2 := by
  let c := (√(2*π))⁻¹ / 2
  let C := 1 + √(volume.real disk / (2*π))
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun k : ℕ => √(k:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, small, endpoint_base_pos, endpoint_high,
    ht.eventually (eventually_gt_atTop (3*(C+1)/c)), endpoint_ratio.eventually
      (lt_mem_nhds (show c < (√(2*π))⁻¹ by exact half_lt_self (by positivity))),
    vacuum_relative.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
    with k hk hs ha hb ht' hr hv
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℝ) < k := zero_lt_one.trans_le hk'
  have hd := exp_pos (-(k:ℝ))
  have hva : gapEntry k 0 0 + exp (-(k:ℝ)) ≤ 3 * gapEntry k 0 0 := by
    rw [(gapEntry_base hk hs).1]
    linarith only [(lt_div_iff₀ hd).mp hv]
  have hsh : exp (-(k:ℝ)) ≤ √(k:ℝ) :=
    (exp_le_one_iff.mpr (neg_nonpos.mpr hkp.le)).trans (Real.one_le_sqrt.mpr hk')
  have hh : gapEntry k k k + exp (-(k:ℝ)) ≤ (C+1) * √(k:ℝ) := by
    rw [add_mul,one_mul]
    exact add_le_add ((le_abs_self _).trans hb) hsh
  have hm := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp ht') (Real.sqrt_pos.mpr hkp)
  have hb' : 3 * ((C+1)*√(k:ℝ)) < c*k := by
    convert hm using 1
    · ring
    · rw [mul_comm _ c,mul_assoc,Real.mul_self_sqrt hkp.le]
  have hu := (lt_div_iff₀ (mul_pos ha hkp)).mp hr
  calc
    _ ≤ (3 * gapEntry k 0 0) * ((C+1)*√(k:ℝ)) :=
      mul_le_mul_of_nonneg_left hh (add_pos ha hd).le |>.trans
        (mul_le_mul_of_nonneg_right hva (by unfold C; positivity))
    _ < _ := by linarith only [hu, mul_lt_mul_of_pos_left hb' ha]

#print axioms critical_shift_negative
end Wigner.Strip.Endpoint
