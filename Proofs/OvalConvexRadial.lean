module
public import OvalAngularMoment
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Calculus.Monotone

@[expose] public section

/-! A convex mask containing an inner disk has the radial regularity needed
by the physical angular moment theorem. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Metric Wigner.Fock
open scoped NNReal

private theorem lipschitz_real_ae_differentiable {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) : ∀ᵐ t : ℝ, DifferentiableAt ℝ f t := by
  let g := fun t : ℝ => (L:ℝ)*t+f t
  have hg : Monotone g := by
    intro x y hxy
    have h := hf.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)] at h
    dsimp [g]
    nlinarith [le_trans (le_abs_self (f x-f y)) h]
  filter_upwards [hg.ae_differentiableAt] with t ht
  have hd : DifferentiableAt ℝ (fun x : ℝ => (L:ℝ)*x) t := by fun_prop
  have h := ht.sub hd
  convert h using 1
  funext x
  simp [g]

theorem convexMask_exists_lipschitz_radial {K : Set ℂ} (hk : IsCompact K)
    (hc : Convex ℝ K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hi : ball (0:ℂ) a ⊆ K) (ho : K ⊆ closedBall (0:ℂ) b) :
    ∃ r : ℝ → ℝ, HasRadialMask K r ∧ (∀ t, a ≤ r t ∧ r t ≤ b) ∧
      ∃ L : ℝ≥0, LipschitzWith L r := by
  have hzero : K ∈ 𝓝 (0:ℂ) := mem_of_superset (ball_mem_nhds _ ha) hi
  let g := fun t : ℝ => gauge K (circleMap 0 1 t)
  have hg (t : ℝ) : 1/b ≤ g t ∧ g t ≤ 1/a := by
    have hn : ‖circleMap 0 1 t‖ = 1 := by simp [norm_circleMap_zero]
    refine ⟨?_,?_⟩
    · simpa only [g,hn] using le_gauge_of_subset_closedBall (absorbent_nhds_zero hzero) hb.le ho
        (x := circleMap 0 1 t)
    · have h := gauge_mono (absorbent_ball_zero ha) hi (circleMap 0 1 t)
      rwa [gauge_ball ha.le, hn] at h
  have hpos (t : ℝ) : 0 < g t := (one_div_pos.mpr hb).trans_le (hg t).1
  let r := fun t => (g t)⁻¹
  have hr (t : ℝ) : a ≤ r t ∧ r t ≤ b := by
    exact ⟨(by
      change a ≤ (g t)⁻¹
      rw [← one_div]
      exact (le_div_iff₀ (hpos t)).2 (by simpa [mul_comm] using (le_div_iff₀ ha).mp (hg t).2)),
      inv_le_of_inv_le₀ hb (by simpa [one_div] using (hg t).1)⟩
  refine ⟨r,⟨fun t => ha.le.trans (hr t).1,?_⟩,hr,?_⟩
  · intro t x hx
    have hsc : circleMap 0 x t = x • circleMap 0 1 t := by
      simp [circleMap, Complex.real_smul]
    have hmem {z : ℂ} : z ∈ K ↔ gauge K z ≤ 1 := by
      rw [gauge_le_one_iff_mem_closure hc hzero, hk.isClosed.closure_eq]
    rw [hsc, hmem, gauge_smul_of_nonneg hx.le, smul_eq_mul]
    change x * g t ≤ 1 ↔ x ≤ (g t)⁻¹
    rw [← one_div, le_div_iff₀ (hpos t)]
  · obtain ⟨L,hL⟩ := hc.lipschitz_gauge hzero
    have hgL : LipschitzWith L g := by
      simpa [g,Function.comp_def] using hL.comp (lipschitzWith_circleMap (0:ℂ) (1:ℝ))
    refine ⟨L * ⟨b^2,sq_nonneg b⟩,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    have hden : 0 < g x * g y := mul_pos (hpos x) (hpos y)
    have hh : r x - r y = (g y-g x)/(g x*g y) := by
      unfold r
      field_simp [(hpos x).ne',(hpos y).ne']
    have he : (g x*g y)⁻¹ ≤ b^2 := by
      rw [mul_inv_rev]
      exact (mul_le_mul (hr y).2 (hr x).2 (ha.le.trans (hr x).1) hb.le).trans_eq (by ring)
    rw [Real.dist_eq,hh,abs_div,abs_of_pos hden,div_eq_mul_inv]
    change _ ≤ ((L:ℝ)*b^2)*dist x y
    have hgxy := hgL.dist_le_mul y x
    rw [Real.dist_eq, dist_comm y x] at hgxy
    exact (mul_le_mul hgxy he (by positivity) (by positivity)).trans_eq (by ring)

theorem convexMask_angular_moment_decay {K : Set ℂ} (hk : IsCompact K)
    (hc : Convex ℝ K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hi : ball (0:ℂ) a ⊆ K) (ho : K ⊆ closedBall (0:ℂ) b) :
    ∃ r : ℝ → ℝ, HasRadialMask K r ∧ Continuous r ∧ (∀ t, a ≤ r t ∧ r t ≤ b) ∧
      ∀ {κ ρ l C : ℝ} {k : ℕ}, 0 < κ → |ρ| ≤ 1/2 → 0 ≤ l → l ≤ κ*a^2 →
        k ≠ 0 → 0 ≤ C →
        localizationExcess (h := 1) zero_lt_one (hk.smul (√(κ*((k:ℝ)+ρ)))) ≤
          C * exp (-l*(k:ℝ)) →
        ‖angularMoment k ρ (fun t => κ*r t^2)‖ ≤
          √((exp (l/2)+C)*(1+C+√(κ*volume.real K/π))*exp 4) * √(k:ℝ) *
            exp (-(Wigner.Fock.critical-(1-l)/2)*(k:ℝ)) := by
  obtain ⟨r,hr,hbnd,L,hL⟩ := convexMask_exists_lipschitz_radial hk hc ha hb hi ho
  refine ⟨r,hr,hL.continuous,hbnd,?_⟩
  intro κ ρ l C k hκ hρ hl hla hk0 hC hE
  have hlow (t : ℝ) : l ≤ κ*r t^2 :=
    hla.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (hbnd t).1 2) hκ.le)
  let s := fun t => κ * r t^2
  have hsL : LipschitzWith ⟨κ*(2*b)*L,by positivity⟩ s := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    have hx := hbnd x
    have hy := hbnd y
    have he : s x-s y = κ * ((r x-r y)*(r x+r y)) := by unfold s; ring
    have hd := hL.dist_le_mul x y
    rw [Real.dist_eq] at hd
    have hsum : 0 < r x+r y := by linarith [hx.1,hy.1]
    rw [Real.dist_eq,he,abs_mul,abs_mul,abs_of_pos hκ,abs_of_pos hsum]
    change _ ≤ κ*(2*b)*(L:ℝ)*dist x y
    have hm := mul_le_mul hd (show r x+r y ≤ 2*b by linarith [hx.2,hy.2])
      (by linarith [hx.1,hy.1]) (by positivity)
    exact (mul_le_mul_of_nonneg_left hm hκ.le).trans_eq (by ring)
  exact hr.angular_moment_decay hk hL.continuous hκ hρ hl hlow hk0 hC hE hsL
    (lipschitz_real_ae_differentiable hsL)

#print axioms convexMask_exists_lipschitz_radial
#print axioms convexMask_angular_moment_decay
end Wigner.Oval
