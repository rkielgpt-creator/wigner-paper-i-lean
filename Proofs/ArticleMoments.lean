module
public import OvalAngularJump
public import OvalConvexNoCorner

@[expose] public section

/-! Article Lemma 6.3. A tail estimate on the physical sampled excess
gives the contour moment bound for all positive indices, the Laurent
series of the exterior continuation, and the interior trace and jump. -/

noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped NNReal Pointwise

private theorem moment_finite_prefix {m : ℕ → ℂ} {γ B : ℝ} (hB : 0 ≤ B)
    (htail : ∀ᶠ k : ℕ in atTop, ‖m k‖ ≤ B * √k * exp (-γ*k)) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 1 ≤ k → ‖m k‖ ≤ D * √k * exp (-γ*k) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 htail
  let q := fun k : ℕ => ‖m k‖ / (√k * exp (-γ*k))
  have hq (k : ℕ) : 0 ≤ q k := by unfold q; positivity
  let D := 1 + B + ∑ k ∈ Finset.range N, q k
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, q k := Finset.sum_nonneg fun k _ => hq k
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro k hk
  by_cases hn : N ≤ k
  · exact (hN k hn).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show B ≤ D by unfold D; linarith)
        (sqrt_nonneg _)) (exp_pos _).le)
  · have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hqk := Finset.single_le_sum (f := q) (fun j _ => hq j)
      (Finset.mem_range.mpr (lt_of_not_ge hn))
    rw [mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp (show q k ≤ D by unfold D; linarith)

variable {K : Set ℂ} {r : ℝ → ℝ} {κ ρ l C : ℝ}

/-- The common moment estimate with its exact square-root loss and
threshold. The series is indexed by k+1 to omit the constant term.
H is the continuous representative of the interior Cauchy branch. -/
theorem HasRadialMask.common_moment_estimate (hr : HasRadialMask K r)
    (hk : IsCompact K) (hc : Convex ℝ K) (hi : K ∈ 𝓝 (0:ℂ))
    (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2) (hl : l ∈ Icc (3/4:ℝ) 1)
    (hs : ∀ t, l ≤ κ * r t^2)
    (hE : ∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hk.smul (√(κ*(k+ρ)))) ≤ C*exp (-l*k)) :
    let s := fun t => κ*r t^2
    let γ := critical-(1-l)/2
    let v := radialMomentCurve s
    let f := angularDensity ρ s
    let U := angularCauchy v f
    let m := fun k => angularMoment k ρ s
    let V := angularLaurent ρ s
    0 < γ ∧
    (∀ k : ℕ, m k = (2*π*Complex.I)⁻¹ * ∫ t in -π..π, v t ^ k * deriv f t) ∧
    (∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 1 ≤ k → ‖m k‖ ≤ D * √k * exp (-γ*k)) ∧
    AnalyticOnNhd ℂ V {w | exp (-γ) < ‖w‖} ∧
    (∀ w : ℂ, exp (-γ) < ‖w‖ →
      HasSum (fun k : ℕ => m (k+1) / (((k+1:ℕ):ℂ) * w^(k+1))) (V w)) ∧
    (∀ θ R : ℝ, exp (-γ) < R → ‖v θ‖ < R → U (circleMap 0 R θ) = V (circleMap 0 R θ)) ∧
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (angularInterior s) ∧ EqOn H U (angularInterior s) ∧
      (∀ θ, ContinuousAt H (v θ)) ∧
      (∀ θ, exp (-γ) < ‖v θ‖ → H (v θ) - V (v θ) = f θ) := by
  intro s γ v f U m V
  obtain ⟨hcont,L,hL,hd⟩ := hr.convex_profile_regular hk hc hi hκ
  have hl' : 1/2 < l := by linarith [hl.1]
  have hl0 : 0 < l := by linarith
  have hγ : 0 < γ := by
    have h := Real.le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)
    norm_num at h
    unfold γ critical
    linarith [hl.1]
  have hC : 0 ≤ C := by
    obtain ⟨k,hk'⟩ := hE.exists
    have h := ((localizationExcess_le_iff zero_lt_one _).mp hk').1
    exact nonneg_of_mul_nonneg_left h (exp_pos _)
  have hp : Function.Periodic s (2*π) := hr.periodic.comp (fun x => κ*x^2)
  obtain ⟨A,hA⟩ := (hp.compact_of_continuous (by positivity) hL.continuous).bddAbove
  have hb (t) : s t ∈ Icc l A := ⟨hs t, hA (mem_range_self t)⟩
  have hV (w : ℂ) (hw : exp (-γ) < ‖w‖) :=
    hr.angular_laurent hk hcont hκ hρ hl0.le hs hC hE hL hd hw
  have he (θ R : ℝ) (hR : exp (-γ) < R) (hR' : ‖v θ‖ < R) :=
    hr.angular_cauchy_continuation hk hcont hκ hρ hl0 hs hC hE hL hd θ hR hR'
  refine ⟨hγ,?_,?_,fun w hw => (hV w hw).1,?_,he,?_⟩
  · intro k
    unfold m angularMoment
    apply congrArg (fun x : ℂ => (2*π*Complex.I)⁻¹ * x)
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(angularDensity_regular hL hb hd ρ).2] with t ht _
    unfold f
    rw [ht.deriv]
  · refine moment_finite_prefix
      (B := √((exp (l/2)+C)*(1+C+√(κ*volume.real K/π))*exp 4)) (sqrt_nonneg _) ?_
    filter_upwards [hE, eventually_ge_atTop 1] with k hk' hk1
    exact hr.angular_moment_decay hk hcont hκ hρ hl0.le hs
      (Nat.one_le_iff_ne_zero.mp hk1) hC hk' hL hd
  · intro w hw
    have h := (hasSum_nat_add_iff' 1).mpr (hV w hw).2
    rw [Finset.sum_range_one, Nat.cast_zero, zero_mul, div_zero, sub_zero] at h
    exact h
  · exact angularCauchy_inner_extension hL hp hl' hb hd ρ (exp (-γ))
      (fun w hw => (hV w hw).1.continuousAt) he

#print axioms HasRadialMask.common_moment_estimate
end Wigner.Oval
