module
public import PaperOneRateAsymptoticElementaryDot

@[expose] public section

/-! Printed pp.32--33: the unique cubic root rho>2 fixes the
small-width equivalent of the existing rate, Gamma(s) ~ (2/3)rho^3 s^3.
The proof brackets the actual crossing by trial energies, using
the existing strictly unique crossing and its exact optimizer.
No inverse-hyperbolic Taylor theorem is needed. -/

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Filter Topology Asymptotics Wigner.Strip
open scoped Topology
local notation "L0" => 𝓝[>] (0:ℝ)

def rateCubicAsymDot (a : ℝ) : ℝ := a^3-3*a^2+1

theorem rateCubic_strict_asym_dot : StrictMonoOn rateCubicAsymDot (Ioi 2) := by
  intro a ha b hb hab
  have ha' : 2<a := ha
  have hb' : 2<b := hb
  have hpos : 0 < b^2+a*b+a^2-3*(a+b) := by
    nlinarith only [sq_nonneg (a-2),sq_nonneg (b-2),
      mul_nonneg (sub_nonneg.mpr ha'.le) (sub_nonneg.mpr hb'.le),ha',hb']
  apply sub_pos.mp
  rw [show rateCubicAsymDot b-rateCubicAsymDot a =
      (b-a)*(b^2+a*b+a^2-3*(a+b)) by unfold rateCubicAsymDot; ring]
  exact mul_pos (sub_pos.mpr hab) hpos

theorem rateCubic_unique_asym_dot : ∃! a : ℝ, 2<a ∧ rateCubicAsymDot a=0 := by
  have hcont : ContinuousOn rateCubicAsymDot (Icc 2 3) := by
    unfold rateCubicAsymDot
    fun_prop
  have h0 : rateCubicAsymDot 2<0 := by norm_num [rateCubicAsymDot]
  have h1 : 0<rateCubicAsymDot 3 := by norm_num [rateCubicAsymDot]
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (by norm_num : (2:ℝ)≤3) hcont
    (show (0:ℝ)∈Icc (rateCubicAsymDot 2) (rateCubicAsymDot 3) from ⟨h0.le,h1.le⟩)
  have ha' : 2<a := lt_of_le_of_ne ha.1 (by intro h; subst a; exact h0.ne he)
  refine ⟨a,⟨ha',he⟩,?_⟩
  intro b hb
  rcases lt_trichotomy b a with h|h|h
  · have hlt := rateCubic_strict_asym_dot hb.1 ha' h
    rw [hb.2,he] at hlt
    exact False.elim ((lt_irrefl (0:ℝ)) hlt)
  · exact h
  · have hlt := rateCubic_strict_asym_dot ha' hb.1 h
    rw [hb.2,he] at hlt
    exact False.elim ((lt_irrefl (0:ℝ)) hlt)

def rateRhoAsymDot : ℝ := Classical.choose rateCubic_unique_asym_dot.exists

theorem rateRho_spec_asym_dot :
    2<rateRhoAsymDot ∧ rateRhoAsymDot^3-3*rateRhoAsymDot^2+1=0 := by
  exact Classical.choose_spec rateCubic_unique_asym_dot.exists

theorem crossPay_twice_asym_dot {s : ℝ} (hs : 0<s) :
    crossPay s (2*s) = tanh s := by
  rw [two_mul,←pair_pay hs hs.le,←slope_eq]
  change pair (E s) (E s)=Wigner.Strip.slope (E s)
  have he := (sub_pos.mpr (E_small hs)).ne'
  have hden : 1-E s*E s ≠ 0 :=
    (sub_pos.mpr (decay.product_below_one (show 0<s+s from add_pos hs hs))).ne'
  have hplus : 1+E s ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (E_pos _).le).ne'
  have hpow : 1-E s^2 ≠ 0 := by simpa only [pow_two] using hden
  unfold pair Wigner.Strip.slope
  field_simp [he,hden,hplus,hpow] <;> ring

theorem crossMarginal_twice_asym_dot {s : ℝ} (hs : 0<s) :
    marginal (K s) (-1) (2*s) = marginal 1 1 s := by
  have he := E_pos s
  have hsmall := E_small hs
  have hsq : E s^2<1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ hsmall he.le (by norm_num : (2:ℕ)≠0)
  have hden : 1-E s^2 ≠ 0 := (sub_pos.mpr hsq).ne'
  have hplus := (add_pos_of_pos_of_nonneg zero_lt_one he.le).ne'
  unfold marginal K
  rw [E_double]
  simp only [neg_one_mul,one_mul,←sub_eq_add_neg]
  field_simp [he.ne',hden,hplus]
  ring

/-- The optimizer shift estimate uses the exact equation already
proved in RateMonotone. No expansion of asinh is needed. -/
theorem trial_shift_asym_dot {a s : ℝ} (ha : 2<a) (hs : 0<s) :
    let x := trialXAsymDot a s
    let t := shift x s
    s<t ∧ t-s ≤ 2*sinh s*(cosh (a*s)-cosh s) := by
  dsimp only
  let x := trialXAsymDot a s
  let t := shift x s
  obtain ⟨hx,hxA⟩ := trial_x_domain_asym_dot ha hs
  have hx₂ : x<2 := (trial_x_le_half_asym_dot a s).trans_lt (by norm_num)
  have ht : s<t := shift_strict hs hx hxA.le
  have hroot : √(2/x)=2*cosh (a*s) := by
    unfold x trialXAsymDot
    rw [show (2:ℝ)/(1/(2*cosh (a*s)^2))=(2*cosh (a*s))^2 by
      field_simp [(Real.cosh_pos (a*s)).ne'],
      Real.sqrt_sq (mul_nonneg (by norm_num) (Real.cosh_pos (a*s)).le)]
  have hS := optimizer_sinh hs hx hx₂
  change sinh (t+s)=√(2/x)*sinh s at hS
  rw [hroot] at hS
  have hmon := Real.sinh_sub_id_strictMono.monotone
    (show 2*s≤t+s by linarith only [ht])
  change sinh (2*s)-2*s ≤ sinh (t+s)-(t+s) at hmon
  rw [hS,show sinh (2*s)=2*sinh s*cosh s by rw [two_mul,Real.sinh_add]; ring] at hmon
  exact ⟨ht,by nlinarith only [hmon]⟩

/-- Concavity of the true cross objective bounds the surplus at
the true optimizer over the diagonal trial, uniformly as s tends to 0. -/
theorem trial_cross_gap_asym_dot {a s : ℝ} (ha : 2<a) (hs : 0<s) :
    let x := trialXAsymDot a s
    0≤C s x-(tanh s-2*s*x) ∧
      C s x-(tanh s-2*s*x) ≤
        (marginal 1 1 s-x)*(2*sinh s*(cosh (a*s)-cosh s)) := by
  dsimp only
  let x := trialXAsymDot a s
  let t := shift x s
  obtain ⟨hx,hxA⟩ := trial_x_domain_asym_dot ha hs
  have hx₂ : x<2 := (trial_x_le_half_asym_dot a s).trans_lt (by norm_num)
  obtain ⟨ht,hshift⟩ := trial_shift_asym_dot ha hs
  change s<t at ht
  change t-s≤2*sinh s*(cosh (a*s)-cosh s) at hshift
  have hopt : C s x=crossPay s (t+s)-x*(t+s) := by
    rw [shift_opt hx hx₂ hs]
    have he : pair (E t) (E s)=crossPay s (t+s) := pair_pay hs (hs.trans ht).le
    change pair (E t) (E s)-x*(t+s) = _
    rw [he]
  have hbase : tanh s-2*s*x ≤ C s x := by
    have h : crossPay s (2*s)-x*(2*s) ≤ C s x :=
      trial ((cross_adm hs).bound (1-E s)) hs.le hx.le (show s≤2*s by linarith)
    rw [crossPay_twice_asym_dot hs] at h
    ring_nf at h ⊢
    linarith only [h]
  have hcoef : 0≤marginal 1 1 s-x := by
    have hh : s<a*s := by nlinarith only [mul_pos (show 0<a-1 by linarith only [ha]) hs]
    have h := diag_adm.decr hs.le hh
    rw [marginal_cosh_asym_dot (a*s)] at h
    exact sub_nonneg.mpr h.le
  let f := fun r : ℝ => crossPay s r-x*r
  have hTs : 2*s<t+s := by linarith only [ht]
  have hder (r : ℝ) (hr : s≤r) :
      HasDerivAt f (marginal (K s) (-1) r-x) r :=
    (cross_adm hs).der _ x r hr
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f
    (fun r => marginal (K s) (-1) r-x) hTs
    (fun r hr => (hder r (by linarith only [hr.1,hs])).continuousAt.continuousWithinAt)
    (fun r hr => hder r (by linarith only [hr.1,hs]))
  have hm := (cross_adm hs).decr (show s≤2*s by linarith) hu.1
  have hle : (f (t+s)-f (2*s))/(t+s-2*s) ≤ marginal (K s) (-1) (2*s)-x := by
    rw [←he]
    exact sub_le_sub_right hm.le x
  have hineq := (div_le_iff₀ (sub_pos.mpr hTs)).mp hle
  change crossPay s (t+s)-x*(t+s)-(crossPay s (2*s)-x*(2*s)) ≤ _ at hineq
  rw [←hopt,crossPay_twice_asym_dot hs,crossMarginal_twice_asym_dot hs,
    show t+s-2*s=t-s by ring] at hineq
  have hh : C s x-(tanh s-2*s*x) ≤ (marginal 1 1 s-x)*(t-s) := by
    ring_nf at hineq ⊢
    linarith only [hineq]
  exact ⟨sub_nonneg.mpr hbase,hh.trans (mul_le_mul_of_nonneg_left hshift hcoef)⟩

theorem trial_x_limit_asym_dot (a : ℝ) :
    Tendsto (trialXAsymDot a) L0 (𝓝 (1/2:ℝ)) := by
  have hc : Tendsto (fun s => 2*cosh (a*s)^2) L0 (𝓝 (2:ℝ)) := by
    simpa using ((cosh_scale_limit_asym_dot a).pow 2).const_mul (2:ℝ)
  unfold trialXAsymDot
  exact (show Tendsto (fun _ : ℝ => (1:ℝ)) L0 (𝓝 1) from tendsto_const_nhds).div
    hc (by norm_num)

theorem trial_cross_gap_cubic_asym_dot {a : ℝ} (ha : 2<a) :
    Tendsto (fun s => (C s (trialXAsymDot a s)-
      (tanh s-2*s*trialXAsymDot a s))/s^3) L0 (𝓝 0) := by
  have hm : Tendsto (fun s => marginal 1 1 s) L0 (𝓝 (1/2:ℝ)) :=
    (trial_x_limit_asym_dot 1).congr' (Eventually.of_forall fun s => by
      change trialXAsymDot 1 s = marginal 1 1 s
      rw [marginal_cosh_asym_dot]
      unfold trialXAsymDot
      rw [one_mul])
  have hM : Tendsto (fun s => marginal 1 1 s-trialXAsymDot a s) L0 (𝓝 0) := by
    simpa using hm.sub (trial_x_limit_asym_dot a)
  have hU : Tendsto (fun s => (marginal 1 1 s-trialXAsymDot a s)*
      (2*(sinh s/s))*((cosh (a*s)-cosh s)/s^2)) L0 (𝓝 0) := by
    have hS : Tendsto (fun s => sinh s/s) L0 (𝓝 1) := by
      simpa using sinh_scale_ratio_asym_dot 1
    simpa using (hM.mul (hS.const_mul (2:ℝ))).mul
      (cosh_scale_difference_ratio_asym_dot a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_nonneg (trial_cross_gap_asym_dot ha (show 0<s from hs)).1
      (pow_nonneg (show 0<s from hs).le 3)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0<s := hs
    have hh := div_le_div_of_nonneg_right (trial_cross_gap_asym_dot ha hs').2
      (show 0≤s^3 by positivity)
    convert hh using 1
    field_simp [hs'.ne']

theorem trial_cross_cubic_asym_dot {a : ℝ} (ha : 2<a) :
    Tendsto (fun s => C s (trialXAsymDot a s)/s^3) L0 (𝓝 (a^2-1/3)) := by
  have h : Tendsto (fun s => (C s (trialXAsymDot a s)-
      (tanh s-2*s*trialXAsymDot a s))/s^3+
      (tanh s-2*s*trialXAsymDot a s)/s^3) L0 (𝓝 (a^2-1/3)) := by
    simpa using (trial_cross_gap_cubic_asym_dot ha).add (trial_base_cubic_asym_dot a)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  field_simp [(show 0<s from hs).ne']
  ring

theorem trial_D_cubic_asym_dot {a : ℝ} (ha : 2<a) :
    Tendsto (fun s => D s (trialXAsymDot a s)/s^3) L0
      (𝓝 (-rateCubicAsymDot a/3)) := by
  have hp : 0<a := (by norm_num : (0:ℝ)<2).trans ha
  have h : Tendsto (fun s => C s (trialXAsymDot a s)/s^3-
      halfJ (trialXAsymDot a s)/s^3) L0 (𝓝 (-rateCubicAsymDot a/3)) := by
    unfold rateCubicAsymDot
    convert (trial_cross_cubic_asym_dot ha).sub (trial_halfJ_cubic_asym_dot hp) using 1
    ring
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  unfold D
  field_simp [(show 0<s from hs).ne']

theorem trial_D_above_crossing_asym_dot {a : ℝ} (ha : 2<a) (haρ : a<rateRhoAsymDot) :
    ∀ᶠ s : ℝ in L0, 0<D s (trialXAsymDot a s) := by
  have hc := rateCubic_strict_asym_dot ha rateRho_spec_asym_dot.1 haρ
  have hρ : rateCubicAsymDot rateRhoAsymDot=0 := rateRho_spec_asym_dot.2
  rw [hρ] at hc
  have ev := (trial_D_cubic_asym_dot ha).eventually
    (lt_mem_nhds (show 0< -rateCubicAsymDot a/3 by linarith only [hc]))
  filter_upwards [ev,self_mem_nhdsWithin] with s h hs
  exact (div_pos_iff_of_pos_right (pow_pos (show 0<s from hs) 3)).mp h

theorem trial_D_below_crossing_asym_dot {a : ℝ} (hρa : rateRhoAsymDot<a) :
    ∀ᶠ s : ℝ in L0, D s (trialXAsymDot a s)<0 := by
  have ha := rateRho_spec_asym_dot.1.trans hρa
  have hc := rateCubic_strict_asym_dot rateRho_spec_asym_dot.1 ha hρa
  have hρ : rateCubicAsymDot rateRhoAsymDot=0 := rateRho_spec_asym_dot.2
  rw [hρ] at hc
  have ev := (trial_D_cubic_asym_dot ha).eventually
    (gt_mem_nhds (show -rateCubicAsymDot a/3<0 by linarith only [hc]))
  filter_upwards [ev,self_mem_nhdsWithin] with s h hs
  by_contra! hh
  exact h.not_ge (div_nonneg hh (pow_nonneg (show 0≤s from (show 0<s from hs).le) 3))

theorem small_eventually_domain_asym_dot :
    ∀ᶠ s : ℝ in L0, 0<s ∧ s<critical := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds crit_pos)]
    with s hs hc using ⟨hs,hc⟩

theorem trial_energy_upper_asym_dot {a : ℝ} (ha : 2<a) (haρ : a<rateRhoAsymDot) :
    ∀ᶠ s : ℝ in L0, energy s<trialXAsymDot a s := by
  filter_upwards [small_eventually_domain_asym_dot,trial_D_above_crossing_asym_dot ha haρ]
    with s hs hd
  have hE := energy_zero hs.1 hs.2
  have hA := (energy_spec hs.1 hs.2).1.2
  have hx := (trial_x_domain_asym_dot ha hs.1).1
  by_contra! hle
  rcases hle.eq_or_lt with h|h
  · rw [h,hE] at hd
    exact (lt_irrefl _ hd)
  · exact (single hs.1 hx h hA.le hd.le).ne' hE

theorem trial_energy_lower_asym_dot {a : ℝ} (hρa : rateRhoAsymDot<a) :
    ∀ᶠ s : ℝ in L0, trialXAsymDot a s<energy s := by
  have ha := rateRho_spec_asym_dot.1.trans hρa
  filter_upwards [small_eventually_domain_asym_dot,trial_D_below_crossing_asym_dot hρa]
    with s hs hd
  have hE := energy_zero hs.1 hs.2
  have hA := (trial_x_domain_asym_dot ha hs.1).2
  have hx := (energy_spec hs.1 hs.2).1.1
  by_contra! hle
  rcases hle.eq_or_lt with h|h
  · rw [←h,hE] at hd
    exact (lt_irrefl _ hd)
  · exact hd.not_ge (single hs.1 hx h hA.le hE.ge).le

theorem marginal_antitone_asym_dot :
    AntitoneOn (marginal 1 1) (Ici 0) := by
  intro p hp q hq hpq
  rcases hpq.eq_or_lt with rfl|h
  · exact le_rfl
  · exact (diag_adm.decr hp h).le

theorem optimizer_ratio_lower_asym_dot {a : ℝ} (ha : 2<a) (haρ : a<rateRhoAsymDot) :
    ∀ᶠ s : ℝ in L0, a<diagonalOptAsymDot s/s := by
  filter_upwards [small_eventually_domain_asym_dot,trial_energy_upper_asym_dot ha haρ]
    with s hs he
  have hp := diagonalOptAsym_spec_dot hs.1 hs.2
  have hp₀ : 0≤diagonalOptAsymDot s := (mul_nonneg (by norm_num : (0:ℝ)≤2) hs.1.le).trans hp.1
  have ha₀ : 0≤a*s := mul_nonneg (by linarith only [ha]) hs.1.le
  apply (lt_div_iff₀ hs.1).mpr
  by_contra! hle
  have hh := marginal_antitone_asym_dot hp₀ ha₀ hle
  rw [hp.2.1,marginal_cosh_asym_dot (a*s)] at hh
  exact he.not_ge hh

theorem optimizer_ratio_upper_asym_dot {a : ℝ} (hρa : rateRhoAsymDot<a) :
    ∀ᶠ s : ℝ in L0, diagonalOptAsymDot s/s<a := by
  have ha := rateRho_spec_asym_dot.1.trans hρa
  filter_upwards [small_eventually_domain_asym_dot,trial_energy_lower_asym_dot hρa]
    with s hs he
  have hp := diagonalOptAsym_spec_dot hs.1 hs.2
  have hp₀ : 0≤diagonalOptAsymDot s := (mul_nonneg (by norm_num : (0:ℝ)≤2) hs.1.le).trans hp.1
  have ha₀ : 0≤a*s := mul_nonneg (by linarith only [ha]) hs.1.le
  apply (div_lt_iff₀ hs.1).mpr
  by_contra! hle
  have hh := marginal_antitone_asym_dot ha₀ hp₀ hle
  rw [hp.2.1,marginal_cosh_asym_dot (a*s)] at hh
  exact he.not_ge hh

theorem optimizer_small_ratio_asym_dot :
    Tendsto (fun s => diagonalOptAsymDot s/s) L0 (𝓝 rateRhoAsymDot) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,hbρ⟩ := exists_between (max_lt rateRho_spec_asym_dot.1 ha)
    exact (optimizer_ratio_lower_asym_dot ((le_max_left _ _).trans_lt hb) hbρ).mono
      fun _ h => ((le_max_right _ _).trans_lt hb).trans h
  · intro b hb
    obtain ⟨a,hρa,hab⟩ := exists_between hb
    exact (optimizer_ratio_upper_asym_dot hρa).mono fun _ h => h.trans hab

theorem optimizer_small_right_zero_asym_dot : Tendsto diagonalOptAsymDot L0 L0 := by
  have hid : Tendsto (fun s:ℝ => s) L0 (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun s => (diagonalOptAsymDot s/s)*s) L0 (𝓝 0) := by
    simpa using optimizer_small_ratio_asym_dot.mul hid
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_mul_cancel₀ _ (show 0<s from hs).ne'
  · exact small_eventually_domain_asym_dot.mono fun s hs =>
      (mul_pos (by norm_num : (0:ℝ)<2) hs.1).trans_le (diagonalOptAsym_spec_dot hs.1 hs.2).1

theorem gamma_small_cubic_ratio_asym_dot :
    Tendsto (fun s => gamma s/s^3) L0 (𝓝 ((2/3:ℝ)*rateRhoAsymDot^3)) := by
  have hd := diagonal_shape_cubic_asym_dot.comp optimizer_small_right_zero_asym_dot
  have h : Tendsto (fun s => (diagonalShapeAsymDot (diagonalOptAsymDot s)/
      (diagonalOptAsymDot s)^3)*(diagonalOptAsymDot s/s)^3) L0
      (𝓝 ((2/3:ℝ)*rateRhoAsymDot^3)) := hd.mul (optimizer_small_ratio_asym_dot.pow 3)
  apply h.congr'
  filter_upwards [small_eventually_domain_asym_dot] with s hs
  have hp : 0<diagonalOptAsymDot s :=
    (mul_pos (by norm_num : (0:ℝ)<2) hs.1).trans_le (diagonalOptAsym_spec_dot hs.1 hs.2).1
  rw [gamma_diagonal_shape_asym_dot hs.1 hs.2]
  field_simp [hp.ne',hs.1.ne']

/-- Literal first asymptotic equivalent on the original open interval. -/
theorem gamma_small_cubic_equiv_asym_dot :
    gamma ~[𝓝[Set.Ioo 0 critical] 0] (fun s => (2/3:ℝ)*rateRhoAsymDot^3*s^3) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hr : 0<rateRhoAsymDot := (by norm_num : (0:ℝ)<2).trans rateRho_spec_asym_dot.1
  have hn : (2/3:ℝ)*rateRhoAsymDot^3 ≠ 0 := (mul_pos (by norm_num) (pow_pos hr 3)).ne'
  have h : Tendsto (fun s => (gamma s/s^3)/((2/3:ℝ)*rateRhoAsymDot^3)) L0 (𝓝 1) := by
    have hh := gamma_small_cubic_ratio_asym_dot.div_const ((2/3:ℝ)*rateRhoAsymDot^3)
    rw [div_self hn] at hh
    exact hh
  refine (h.congr' ?_).mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  filter_upwards [self_mem_nhdsWithin] with s hs
  change (gamma s/s^3)/((2/3:ℝ)*rateRhoAsymDot^3) =
    gamma s/((2/3:ℝ)*rateRhoAsymDot^3*s^3)
  field_simp [hn,(show 0<s from hs).ne']

#print axioms rateCubic_strict_asym_dot
#print axioms rateCubic_unique_asym_dot
#print axioms rateRho_spec_asym_dot
#print axioms crossPay_twice_asym_dot
#print axioms crossMarginal_twice_asym_dot
#print axioms trial_shift_asym_dot
#print axioms trial_cross_gap_asym_dot
#print axioms trial_x_limit_asym_dot
#print axioms trial_cross_gap_cubic_asym_dot
#print axioms trial_cross_cubic_asym_dot
#print axioms trial_D_cubic_asym_dot
#print axioms trial_D_above_crossing_asym_dot
#print axioms trial_D_below_crossing_asym_dot
#print axioms small_eventually_domain_asym_dot
#print axioms trial_energy_upper_asym_dot
#print axioms trial_energy_lower_asym_dot
#print axioms marginal_antitone_asym_dot
#print axioms optimizer_ratio_lower_asym_dot
#print axioms optimizer_ratio_upper_asym_dot
#print axioms optimizer_small_ratio_asym_dot
#print axioms optimizer_small_right_zero_asym_dot
#print axioms gamma_small_cubic_ratio_asym_dot
#print axioms gamma_small_cubic_equiv_asym_dot
end Wigner.Fock.Rate
