module
public import RateCritical
public import RateAngular

@[expose] public section

/-! Slack in the strip width for every strictly suboptimal exponent. -/

noncomputable section
namespace Wigner.Fock.Rate
open Real Filter Set Topology

theorem inner_width {s g : ℝ} (hs : 0 < s) (hc : s ≤ critical) (hg : g < gamma s) :
    ∃ v, 0 < v ∧ v < s ∧ g < gamma v := by
  have ev : ∀ᶠ v : ℝ in 𝓝[<] s, 0 < v ∧ v < s := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)]
      with v hv hp using ⟨hp,hv⟩
  rcases hc.eq_or_lt with e|e
  · subst s
    rw [gamma_critical] at hg
    obtain ⟨v,⟨h,h'⟩,h''⟩ := (ev.and (gamma_critical_limit.eventually (lt_mem_nhds hg))).exists
    exact ⟨v,h,h',h''⟩
  have hE := (energy_spec hs e).1
  have hcont : ContinuousWithinAt halfJ (Ioi (energy s)) (energy s) :=
    (env_cont (diag_adm.bound (1/2)) le_rfl (energy s) (mem_Ici.mpr hE.1.le)).mono
      (fun _ h => hE.1.le.trans (le_of_lt h))
  rw [gamma,cost_eq hE.1.le] at hg
  have evx : ∀ᶠ x : ℝ in 𝓝[>] (energy s), energy s < x ∧ x < A s ∧ g < 2 * halfJ x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hE.2),
      (hcont.tendsto.const_mul 2).eventually (lt_mem_nhds hg)]
      with x h h' h'' using ⟨h,h',h''⟩
  obtain ⟨x,hEx,hA,hg'⟩ := evx.exists
  have hx := hE.1.trans hEx
  obtain ⟨r,hr,_,he⟩ := C_opt hs hx hA.le
  have hpos := single hs hE.1 hEx hA.le (energy_zero hs e).ge
  rw [D,he] at hpos
  have ht : ContinuousAt (fun v => crossPay v r - x*r - halfJ x) s := by
    have hh := (E_pos s).ne'
    have hi := (cross_adm hs).den r hr.le
    unfold crossPay payoff K E at *
    fun_prop (disch := first | exact hh | exact hi.ne')
  have ev' : ∀ᶠ v in 𝓝[<] s, 0 < crossPay v r - x*r - halfJ x :=
    ht.continuousWithinAt (Ioi_mem_nhds hpos)
  obtain ⟨v,⟨hv,hv'⟩,h'⟩ := (ev.and ev').exists
  have hv'' := hv'.trans e
  have hC : crossPay v r - x*r ≤ C v x :=
    trial ((cross_adm hv).bound _) hv.le hx.le (hv'.trans hr).le
  have hd : 0 < D v x := by unfold D; linarith only [hC,h']
  have hEv := (energy_spec hv hv'').1
  have hh : energy v ≤ x := by
    by_contra! h
    have hn := single hv hx h hEv.2.le hd.le
    exact hn.ne' (energy_zero hv hv'')
  refine ⟨v,hv,hv',?_⟩
  rw [gamma,cost_eq hEv.1.le]
  exact hg'.trans_le (mul_le_mul_of_nonneg_left
    (env_anti (diag_adm.bound (1/2)) le_rfl hEv.1.le hh) (by norm_num))

end Wigner.Fock.Rate

noncomputable section
namespace Wigner.Fock.Rate
open Real

/-- The Mehler estimate with a geometric angular margin and arbitrary
strictly subcritical target exponent, including the critical strip itself. -/
theorem angular_gain_below_rate {U V W s g : ℝ} (hs : 0 < s) (hc : s ≤ critical)
    (hU : 1 ≤ U) (hu : U < V) (hw : V < W) (hg : g < gamma s) :
    ∃ v : ℝ, 0 < v ∧ v < s ∧ ∀ σ : ℝ, v < σ →
    ∃ d δ κ : ℝ, 0 < d ∧ 0 < δ ∧ 0 < κ ∧ 0 < exp (-2*(σ-v)) ∧
      exp (-2*(σ-v)) < 1 ∧
      ∀ (n m : ℕ) (h : ℝ) (z : ℂ), n ≤ m → 0 < h → 2*((n:ℝ)*h) ≤ U → W ≤ ‖z‖ ^ 2 →
      d * ‖cross h z n m‖ ^ 2 * exp (-2*σ) ^ (m-n) ≤
        ((π*h)^2)⁻¹ * exp (-2 * (((min (cost U (n*h)) g + cost U (m*h))/2 +
          δ + κ*(‖z‖ ^ 2 - W)) / h)) * exp (-2*(σ-v)) ^ (m-n) := by
  obtain ⟨v,hv,hvs,hg'⟩ := inner_width hs hc hg
  have hvc := hvs.trans_le hc
  have hv0 := (gamma_bound hv hvc).1
  have hvg : g ≤ V * gamma v := hg'.le.trans
    (le_mul_of_one_le_left hv0.le (hU.trans hu.le))
  exact ⟨v,hv,hvs,fun _ h => angular_gain_clipped hv hvc h (by linarith only [hU]) hu hw hvg⟩

end Wigner.Fock.Rate
#print axioms Wigner.Fock.Rate.rate_cost
#print axioms Wigner.Fock.Rate.uniform_cost
#print axioms Wigner.Fock.Rate.angular_gain_below_rate
