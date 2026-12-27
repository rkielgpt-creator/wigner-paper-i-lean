module
public import EndpointCompression
public import EndpointSmooth
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Negative determinant and violating Hermite state at the critical strip
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of strip.tex 337-363
at 735b4bc4. The trial and pairing formulas are Account 5's. The determinant
uses the relative estimates, Stirling's formula and the operator HS identity.
-/
noncomputable section
namespace Wigner.Strip.Endpoint
open Real MeasureTheory Filter Topology
open Wigner.Fock (disk hermite_memLp wigner)

def endpointBlock (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![gapEntry k 0 0, gapEntry k k 0; gapEntry k 0 k, gapEntry k k k]

theorem endpointBlock_det (k : ℕ) :
    (endpointBlock k).det = gapEntry k 0 0 * gapEntry k k k - gapEntry k 0 k ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [endpointBlock, gapEntry_symm k k 0, sq]

theorem endpoint_base_pos :
    ∀ᶠ k : ℕ in atTop, 0 < gapEntry k 0 0 := by
  filter_upwards [eventually_ge_atTop 1, small] with k hk hs
  rw [(gapEntry_base hk hs).1]
  exact (vacuum_bounds hk hs).1

theorem endpoint_determinant : ∀ᶠ k : ℕ in atTop, (endpointBlock k).det < 0 := by
  let c := (√(2*π))⁻¹ / 2
  let C := 1 + √(volume.real disk / (2*π))
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun k : ℕ => √(k:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, endpoint_base_pos, endpoint_high,
    ht.eventually (eventually_gt_atTop (C/c)), endpoint_ratio.eventually
      (lt_mem_nhds (show c < (√(2*π))⁻¹ by exact half_lt_self (by positivity)))]
    with k hk ha hb hs hr
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hh : gapEntry k k k < c * k := by
    refine lt_of_le_of_lt ((le_abs_self _).trans hb) ?_
    have hm := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hs) (Real.sqrt_pos.mpr hk')
    convert hm using 1
    rw [mul_comm _ c, mul_assoc, Real.mul_self_sqrt hk'.le]
  have hu := (lt_div_iff₀ (mul_pos ha hk')).mp hr
  rw [endpointBlock_det, sub_neg]
  exact (mul_lt_mul_of_pos_left hh ha).trans (by convert hu using 1; ring)

/-- One choice of coefficients is (-B₀ₖ, B₀₀). Its gap form is B₀₀ det B. -/
theorem endpoint_trial :
    ∀ᶠ k : ℕ in atTop,
      let f := trial (k:ℝ)⁻¹ k (-gapEntry k 0 k) (gapEntry k 0 0)
      MemLp f 2 ∧ 0 < (∫ t, ‖f t‖^2) ∧
        (∫ t, ‖f t‖^2) < ∫ z in shape k, (wigner (k:ℝ)⁻¹ f f z.re z.im).re := by
  filter_upwards [eventually_ge_atTop 1, compact_radius, endpoint_base_pos,
    endpoint_determinant] with k hk hc ha hd
  have hh : 0 < (k:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hk)
  have hn := mul_neg_of_pos_of_neg ha hd
  rw [endpointBlock_det] at hn
  dsimp only
  refine ⟨((hermite_memLp hh 0).const_mul ((-gapEntry k 0 k:ℝ):ℂ)).add
    ((hermite_memLp hh k).const_mul ((gapEntry k 0 0:ℝ):ℂ)), ?_⟩
  rw [trial_mass hh hk, trial_integral hk hc]
  refine ⟨by positivity, ?_⟩
  have hne : 0 ≠ k := by omega
  simp only [gapEntry, hne, ite_false, ite_true] at hn ⊢
  linarith only [hn]

#print axioms endpoint_determinant
#print axioms endpoint_trial
end Wigner.Strip.Endpoint
