module
public import PaperOneRateAsymptoticOptimizersDot
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-! Printed pp.32--33: as s increases to critical, with
z = 1 - s/critical, the existing gamma satisfies
1 - gamma s ~ z log(1/z). Use the exact crossing secant algebra
of the existing optimizers rather than differentiating the envelope. -/

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Filter Topology Asymptotics
open scoped Topology
local notation "Lc" => 𝓝[<] critical

def criticalDistanceAsymDot (s : ℝ) : ℝ := 1-s/critical

def criticalCoeffAsymDot (s : ℝ) : ℝ :=
  (crossZAsymDot s+diagonalZAsymDot s)/2 +
    diagonalOptAsymDot s-crossOptAsymDot s

theorem critical_eventually_domain_asym_dot :
    ∀ᶠ s : ℝ in Lc, 0<s ∧ s<critical := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds crit_pos)]
    with s hc hs using ⟨hs,hc⟩

theorem critical_E_half_asym_dot : E critical = 1/2 := by
  have h : 2*E critical = 1 := critical_eq
  linarith only [h]

theorem critical_K_limit_asym_dot : Tendsto K Lc (𝓝 (1/2:ℝ)) := by
  have hk : K critical = 1/2 := by
    unfold K
    rw [critical_E_half_asym_dot]
    norm_num
  rw [←hk]
  have h : ContinuousAt K critical := by
    unfold K E
    fun_prop (disch := positivity)
  exact h.tendsto.mono_left nhdsWithin_le_nhds

theorem critical_optimizer_Z_limit_asym_dot :
    Tendsto diagonalZAsymDot Lc (𝓝 0) ∧
    Tendsto crossZAsymDot Lc (𝓝 0) := by
  have hE : Tendsto (fun s => 2*energy s) Lc (𝓝 0) := by
    simpa using energy_critical_limit.const_mul (2:ℝ)
  have ev := critical_eventually_domain_asym_dot
  have hk : ∀ᶠ s in Lc, (1/4:ℝ)<K s :=
    critical_K_limit_asym_dot.eventually (lt_mem_nhds (show (1/4:ℝ)<(1/2:ℝ) by norm_num))
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hE ?_ ?_
    · exact ev.mono fun s hs => (optimizerZ_asym_bounds_dot hs.1 hs.2).1.le
    · filter_upwards [ev] with s hs
      obtain ⟨hZ,hZ',_,_⟩ := optimizerZ_asym_bounds_dot hs.1 hs.2
      have hx := (energy_spec hs.1 hs.2).1.1
      have hden : 0 < 1+diagonalZAsymDot s := add_pos_of_pos_of_nonneg zero_lt_one hZ.le
      have hm := (eq_div_iff (pow_ne_zero 2 hden.ne')).mp
        (optimizerZ_asym_marginals_dot hs.1 hs.2).1
      have hb : (1+diagonalZAsymDot s)^2 ≤ (2:ℝ)^2 :=
        pow_le_pow_left₀ hden.le (by linarith only [hZ']) 2
      have hh := mul_le_mul_of_nonneg_left hb hx.le
      nlinarith only [hm,hh]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hE ?_ ?_
    · exact ev.mono fun s hs => (optimizerZ_asym_bounds_dot hs.1 hs.2).2.2.1.le
    · filter_upwards [ev,hk] with s hs hK
      obtain ⟨_,_,hZ,hZ'⟩ := optimizerZ_asym_bounds_dot hs.1 hs.2
      have hx := (energy_spec hs.1 hs.2).1.1
      have hden : 0<1-crossZAsymDot s := sub_pos.mpr hZ'
      have hm := (eq_div_iff (pow_ne_zero 2 hden.ne')).mp
        (optimizerZ_asym_marginals_dot hs.1 hs.2).2
      have hb : (1-crossZAsymDot s)^2 ≤ (1:ℝ)^2 :=
        pow_le_pow_left₀ hden.le (by linarith only [hZ]) 2
      have hh := mul_le_mul_of_nonneg_left hb hx.le
      have hKz := mul_le_mul_of_nonneg_right
        (show (1/2:ℝ)≤2*K s by linarith only [hK]) hZ.le
      nlinarith only [hm,hh,hKz]

theorem critical_optimizer_Z_ratio_asym_dot :
    Tendsto (fun s => diagonalZAsymDot s/energy s) Lc (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun s => crossZAsymDot s/energy s) Lc (𝓝 1) := by
  obtain ⟨hJ,hC⟩ := critical_optimizer_Z_limit_asym_dot
  have h1 : Tendsto (fun _ : ℝ => (1:ℝ)) Lc (𝓝 1) := tendsto_const_nhds
  have hK : Tendsto (fun s => 2*K s) Lc (𝓝 1) := by
    convert critical_K_limit_asym_dot.const_mul (2:ℝ) using 1
    norm_num
  constructor
  · have h : Tendsto (fun s => (1+diagonalZAsymDot s)^2/2) Lc
        (𝓝 (1/2:ℝ)) := by
      simpa using ((h1.add hJ).pow 2).div_const (2:ℝ)
    apply h.congr'
    filter_upwards [critical_eventually_domain_asym_dot] with s hs
    have hz := (optimizerZ_asym_bounds_dot hs.1 hs.2).1
    have hx := (energy_spec hs.1 hs.2).1.1
    have hden : 1+diagonalZAsymDot s ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one hz.le).ne'
    have hm := (eq_div_iff (pow_ne_zero 2 hden)).mp
      (optimizerZ_asym_marginals_dot hs.1 hs.2).1
    apply (eq_div_iff hx.ne').mpr
    nlinarith only [hm]
  · have h : Tendsto (fun s => (1-crossZAsymDot s)^2/(2*K s)) Lc
        (𝓝 1) := by
      have hh : Tendsto ((fun s:ℝ => (1-crossZAsymDot s)^2) /
          (fun s:ℝ => 2*K s)) Lc (𝓝 1) := by
        simpa only [sub_zero,one_pow,div_one] using ((h1.sub hC).pow 2).div hK one_ne_zero
      refine hh.congr' (Eventually.of_forall fun s => ?_)
      simp only [Pi.div_apply]
    apply h.congr'
    filter_upwards [critical_eventually_domain_asym_dot] with s hs
    obtain ⟨_,_,_,hz⟩ := optimizerZ_asym_bounds_dot hs.1 hs.2
    have hx := (energy_spec hs.1 hs.2).1.1
    have hm := (eq_div_iff (pow_ne_zero 2 (sub_pos.mpr hz).ne')).mp
      (optimizerZ_asym_marginals_dot hs.1 hs.2).2
    have hKne : 2*K s ≠ 0 := (mul_pos (by norm_num) (cross_adm hs.1).pos).ne'
    apply (div_eq_div_iff hKne hx.ne').mpr
    calc
      (1-crossZAsymDot s)^2*energy s = energy s*(1-crossZAsymDot s)^2 := mul_comm _ _
      _ = 2*K s*crossZAsymDot s := hm
      _ = crossZAsymDot s*(2*K s) := mul_comm _ _

theorem critical_coeff_limit_asym_dot :
    Tendsto criticalCoeffAsymDot Lc (𝓝 critical) := by
  obtain ⟨hJ,hC⟩ := critical_optimizer_Z_limit_asym_dot
  obtain ⟨hJr,hCr⟩ := critical_optimizer_Z_ratio_asym_dot
  have hratio : Tendsto (fun s => crossZAsymDot s/diagonalZAsymDot s) Lc
      (𝓝 (2:ℝ)) := by
    have h : Tendsto (fun s => (crossZAsymDot s/energy s) /
        (diagonalZAsymDot s/energy s)) Lc (𝓝 (2:ℝ)) := by
      convert hCr.div hJr (by norm_num : (1/2:ℝ) ≠ 0) using 1
      norm_num
    apply h.congr'
    filter_upwards [critical_eventually_domain_asym_dot] with s hs
    have hE := (energy_spec hs.1 hs.2).1.1.ne'
    have hZ := (optimizerZ_asym_bounds_dot hs.1 hs.2).1.ne'
    field_simp [hE,hZ]
  have h : Tendsto (fun s => (crossZAsymDot s+diagonalZAsymDot s)/2 +
      log (crossZAsymDot s/diagonalZAsymDot s)/2) Lc (𝓝 critical) := by
    simpa [critical] using ((hC.add hJ).div_const (2:ℝ)).add
      ((hratio.log (by norm_num : (2:ℝ)≠0)).div_const (2:ℝ))
  apply h.congr'
  exact Eventually.of_forall fun s => by
    unfold criticalCoeffAsymDot
    change (crossZAsymDot s+diagonalZAsymDot s)/2 + log (crossZAsymDot s/diagonalZAsymDot s)/2 = _
    rw [←optimizerZ_asym_log_difference_dot]
    ring

theorem critical_E_distance_asym_dot :
    Tendsto (fun s => (E s - 1/2)/(critical-s)) Lc (𝓝 1) := by
  have hE : Tendsto E Lc (𝓝 (1/2:ℝ)) := by
    rw [←critical_E_half_asym_dot]
    exact (show ContinuousAt E critical by unfold E; fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds
  have hff (s : ℝ) : HasDerivAt (fun t => E t-1/2) (E s*(-2)) s := by
    simpa [E] using (((hasDerivAt_id' s).const_mul (-2:ℝ)).exp.sub_const (1/2:ℝ))
  have hgg (s : ℝ) : HasDerivAt (fun t => critical-t) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub critical
  have hfa : Tendsto (fun s => E s-1/2) Lc (𝓝 0) := by
    simpa using hE.sub_const (1/2:ℝ)
  have hid : Tendsto (fun s : ℝ => s) Lc (𝓝 critical) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hga : Tendsto (fun s => critical-s) Lc (𝓝 0) := by
    simpa using hid.const_sub critical
  have hder : Tendsto (fun s => E s*(-2)/(-1)) Lc (𝓝 1) := by
    convert (hE.mul_const (-2:ℝ)).div_const (-1:ℝ) using 1
    norm_num
  exact HasDerivAt.lhopital_zero_nhdsLT (Eventually.of_forall hff)
    (Eventually.of_forall hgg) (Eventually.of_forall fun _ => by norm_num)
    hfa hga hder

theorem critical_distance_pos_asym_dot {s : ℝ} (hs : 0<s) (hc : s<critical) :
    0<criticalDistanceAsymDot s ∧ criticalDistanceAsymDot s<1 := by
  unfold criticalDistanceAsymDot
  exact ⟨sub_pos.mpr ((div_lt_one crit_pos).mpr hc),
    sub_lt_self _ (div_pos hs crit_pos)⟩

theorem critical_distance_limit_asym_dot :
    Tendsto criticalDistanceAsymDot Lc (𝓝 0) := by
  have h : Continuous criticalDistanceAsymDot := by
    unfold criticalDistanceAsymDot
    fun_prop
  have he : criticalDistanceAsymDot critical=0 := by
    unfold criticalDistanceAsymDot
    rw [div_self crit_pos.ne',sub_self]
  rw [←he]
  exact h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem critical_energy_distance_ratio_asym_dot :
    Tendsto (fun s => energy s/criticalDistanceAsymDot s) Lc (𝓝 1) := by
  have h : Tendsto (fun s => critical*((E s-1/2)/(critical-s)) /
      criticalCoeffAsymDot s) Lc (𝓝 1) := by
    have hh : Tendsto ((fun s:ℝ => critical*((E s-1/2)/(critical-s))) /
        criticalCoeffAsymDot) Lc (𝓝 1) := by
      simpa only [mul_one,div_self crit_pos.ne'] using
        (critical_E_distance_asym_dot.const_mul critical).div
          critical_coeff_limit_asym_dot crit_pos.ne'
    refine hh.congr' (Eventually.of_forall fun s => ?_)
    simp only [Pi.div_apply]
  apply h.congr'
  filter_upwards [critical_eventually_domain_asym_dot] with s hs
  have he := crossing_asym_exact_dot hs.1 hs.2
  change E s-1/2 = energy s*criticalCoeffAsymDot s at he
  have hCne : criticalCoeffAsymDot s ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    have hh := E_anti hs.2
    rw [critical_E_half_asym_dot] at hh
    linarith only [he,hh]
  have hd := (critical_distance_pos_asym_dot hs.1 hs.2).1.ne'
  rw [he]
  unfold criticalDistanceAsymDot at hd ⊢
  field_simp [crit_pos.ne',(sub_pos.mpr hs.2).ne',hCne,hd]

/-- Literal second asymptotic equivalent in ratio form, for every
positive subcritical width approaching the critical width. -/
theorem gamma_critical_log_ratio_asym_dot :
    Tendsto (fun s => (1-gamma s)/
      (criticalDistanceAsymDot s*log (1/criticalDistanceAsymDot s))) Lc (𝓝 1) := by
  obtain ⟨hJ,_⟩ := critical_optimizer_Z_limit_asym_dot
  obtain ⟨hJr,_⟩ := critical_optimizer_Z_ratio_asym_dot
  have hJz : Tendsto (fun s => diagonalZAsymDot s/criticalDistanceAsymDot s) Lc
      (𝓝 (1/2:ℝ)) := by
    have h := hJr.mul critical_energy_distance_ratio_asym_dot
    have ht : Tendsto (fun s => (diagonalZAsymDot s/energy s)*
        (energy s/criticalDistanceAsymDot s)) Lc (𝓝 (1/2:ℝ)) := by simpa using h
    apply ht.congr'
    filter_upwards [critical_eventually_domain_asym_dot] with s hs
    have hE := (energy_spec hs.1 hs.2).1.1.ne'
    have hz := (critical_distance_pos_asym_dot hs.1 hs.2).1.ne'
    field_simp [hE,hz]
  have hzGT : Tendsto criticalDistanceAsymDot Lc (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨critical_distance_limit_asym_dot,
      critical_eventually_domain_asym_dot.mono fun s hs =>
        (critical_distance_pos_asym_dot hs.1 hs.2).1⟩
  have hlog : Tendsto (fun s => log (criticalDistanceAsymDot s)) Lc atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hzGT
  have h1 : Tendsto (fun _ : ℝ => (1:ℝ)) Lc (𝓝 1) := tendsto_const_nhds
  have hnum : Tendsto (fun s => 1+diagonalZAsymDot s -
      log (diagonalZAsymDot s/criticalDistanceAsymDot s)) Lc
      (𝓝 (1-log (1/2))) := by
    simpa using (h1.add hJ).sub (hJz.log (by norm_num : (1/2:ℝ)≠0))
  have hrem := hnum.div_atBot hlog
  have h : Tendsto (fun s => (energy s/criticalDistanceAsymDot s) *
      (1-(1+diagonalZAsymDot s -
        log (diagonalZAsymDot s/criticalDistanceAsymDot s))/
        log (criticalDistanceAsymDot s))) Lc (𝓝 1) := by
    simpa using critical_energy_distance_ratio_asym_dot.mul (h1.sub hrem)
  apply h.congr'
  filter_upwards [critical_eventually_domain_asym_dot] with s hs
  have hz := critical_distance_pos_asym_dot hs.1 hs.2
  have hJpos := (optimizerZ_asym_bounds_dot hs.1 hs.2).1
  have hl : log (criticalDistanceAsymDot s) ≠ 0 := (log_neg hz.1 hz.2).ne
  rw [gamma_asym_exact_dot hs.1 hs.2,log_div hJpos.ne' hz.1.ne',
    one_div,log_inv]
  field_simp [hz.1.ne',hl]
  ring

theorem gamma_critical_log_equiv_asym_dot :
    (fun s => 1-gamma s) ~[𝓝[Set.Ioo 0 critical] critical]
      (fun s => criticalDistanceAsymDot s*log (1/criticalDistanceAsymDot s)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  exact gamma_critical_log_ratio_asym_dot.mono_left
    (nhdsWithin_mono _ Ioo_subset_Iio_self)

#print axioms critical_eventually_domain_asym_dot
#print axioms critical_E_half_asym_dot
#print axioms critical_K_limit_asym_dot
#print axioms critical_optimizer_Z_limit_asym_dot
#print axioms critical_optimizer_Z_ratio_asym_dot
#print axioms critical_coeff_limit_asym_dot
#print axioms critical_E_distance_asym_dot
#print axioms critical_distance_pos_asym_dot
#print axioms critical_distance_limit_asym_dot
#print axioms critical_energy_distance_ratio_asym_dot
#print axioms gamma_critical_log_ratio_asym_dot
#print axioms gamma_critical_log_equiv_asym_dot
end Wigner.Fock.Rate
