module
public import RateClipped

@[expose] public section

/-!
Uniform comparison with clipped actions. Perturb both energies by the same
positive amount before optimizing. This covers zero energies without a
maximizer at infinity and preserves the angular penalty.
-/

noncomputable section
namespace Wigner.Fock.Rate
open Real Filter Set Topology Wigner.Strip

variable {U V W a b x s g δ : ℝ}

theorem cost_trial (hx : 0 ≤ x) {t : ℝ} (ht : 0 ≤ t) :
    tanh t - 2*x*t ≤ cost 1 x := by
  have h : diagPay t - x*t ≤ halfJ x := trial (diag_adm.bound _) le_rfl hx ht
  rw [diag_pay,cost_eq hx]
  linarith only [h]

theorem small_increase (hV : 0 < V) (hu : U ≤ V) (ha : 0 ≤ a) (hd : 0 < δ) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, cost U a ≤ V * cost 1 (a/V + e) + δ := by
  obtain ⟨p,hp,htrial⟩ := cost_approachable U a (δ/2) (by positivity)
  have htrial' := htrial.trans (decay.increase hu hp)
  rw [Decay.action,slope_eq] at htrial'
  have hlt : cost U a < V*(tanh p - 2*(a/V+0)*p)+δ := by
    have h : V*(tanh p - 2*(a/V+0)*p) = V*tanh p - 2*a*p := by field_simp; ring
    rw [h]
    linarith only [htrial',hd]
  have hc : ContinuousWithinAt (fun e => V*(tanh p - 2*(a/V+e)*p)+δ) (Ioi 0) 0 := by
    fun_prop
  filter_upwards [self_mem_nhdsWithin,hc (Ioi_mem_nhds hlt)] with e he he'
  have he0 : 0 < e := he
  have h := cost_trial (show 0 ≤ a/V+e by positivity) hp
  exact le_trans (show cost U a ≤ V*(tanh p - 2*(a/V+e)*p)+δ from
    le_of_lt he') (add_le_add_left (mul_le_mul_of_nonneg_left h hV.le) _)

theorem uniform_cost_at (hs : 0 < s) (hc : s < critical) (hV : 0 < V)
    (hu : U < V) (hw : V < W) (hg : g ≤ V*gamma s)
    {d : ℝ} (hd : 0 < d) (hds : d ≤ s) (hcut : U/2/V < A d)
    (ha : 0 ≤ a) (hab : a ≤ b) (ha' : 2*a ≤ U)
    (hδ : 0 < δ) (hgap : 2*δ ≤ (W-V)*(1-decay.E d)^2) :
    ∃ t u : ℝ, d ≤ t ∧ d ≤ u ∧
      (min (cost U a) g + cost U b)/2 + δ ≤
        W*pair (decay.E t) (decay.E u) - a*t - b*u + s*(b-a) := by
  have hA : a/V < A d := lt_of_le_of_lt
    (div_le_div_of_nonneg_right (by linarith only [ha']) hV.le) hcut
  have hsmall : A d < 1/2 := by
    have h := diag_adm.decr le_rfl (show 0 < 2*d by positivity)
    rw [show marginal 1 1 0 = 1/2 by norm_num [marginal]] at h
    exact h
  have hev : ∀ᶠ e : ℝ in 𝓝[>] 0, a/V + e < A d := by
    have hc' : ContinuousWithinAt (fun e : ℝ => a/V + e) (Ioi 0) 0 := by fun_prop
    exact hc' (Iio_mem_nhds (show a/V + 0 < A d by simpa))
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,hA',hx,hy⟩ := (hp.and (hev.and ((small_increase hV hu.le ha hδ).and
    (small_increase hV hu.le (ha.trans hab) hδ)))).exists
  have hxy : a/V + e ≤ b/V + e := by
    gcongr
  obtain ⟨t,u,ht,hu',hmu,h⟩ := rate_cost hs hc (show 0 < a/V + e by positivity)
    hxy (hA'.trans hsmall)
  obtain ⟨ht',hu''⟩ := hmu d hd hds hA'.le
  refine ⟨t,u,ht',hu'',?_⟩
  have hb := (decay.pair_uniform hd ht' hu'').2
  have hgain := hgap.trans (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hw.le))
  have hmin : min (cost U a) g ≤ V*min (cost 1 (a/V+e)) (gamma s)+δ := by
    rw [mul_min_of_nonneg _ _ hV.le]
    rcases le_total (V*cost 1 (a/V+e)) (V*gamma s) with h|h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans hx
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith only [hg,hδ])
  have hcmp := mul_le_mul_of_nonneg_left h hV.le
  have hlin : V*(pair (decay.E t) (decay.E u) - (a/V + e)*t - (b/V + e)*u +
      s*((b/V + e)-(a/V + e))) = V*pair (decay.E t) (decay.E u) -
      a*t - b*u + s*(b-a) - V*e*(t+u) := by
    field_simp
    ring
  rw [hlin] at hcmp
  linarith only [hcmp,hmin,hy,hgain,show 0 < V*e*(t+u) by positivity]

/-- Uniform margin on the low block, valid even when one or both energies vanish.
U, V and W denote squared radii. -/
theorem uniform_cost (hs : 0 < s) (hc : s < critical) (hU : 0 < U)
    (hu : U < V) (hw : V < W) (hg : g ≤ V*gamma s) :
    ∃ d δ : ℝ, 0 < d ∧ 0 < δ ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ b → 2*a ≤ U →
    ∃ t u : ℝ, d ≤ t ∧ d ≤ u ∧
      (min (cost U a) g + cost U b)/2 + δ ≤
        W*pair (decay.E t) (decay.E u) - a*t - b*u + s*(b-a) := by
  have hV := hU.trans hu
  have hx : U/2/V < 1/2 := (div_lt_iff₀ hV).mpr (by linarith)
  obtain ⟨p,hp,hpx,_⟩ := low_optimizer (by positivity) hx
  let d := min s (p/4)
  have hd : 0 < d := lt_min hs (by positivity)
  have hdp : 2*d < p := by
    have h : d ≤ p/4 := min_le_right _ _
    linarith only [h,hp]
  have hcut : U/2/V < A d := hpx.ge.trans_lt (diag_adm.decr (by positivity) hdp)
  let δ := (W-V)*(1-decay.E d)^2/2
  have hd' : 0 < 1-decay.E d := sub_pos.mpr (decay.below_one hd)
  have hgap : 0 < W-V := sub_pos.mpr hw
  have hδ : 0 < δ := div_pos (mul_pos hgap (pow_pos hd' _)) (by norm_num)
  refine ⟨d,δ,hd,hδ,?_⟩
  intro a b ha hab ha'
  exact uniform_cost_at hs hc hV hu hw hg hd (min_le_left _ _) hcut ha hab ha' hδ
    (by unfold δ; linarith)

end Wigner.Fock.Rate
