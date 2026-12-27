module
public import RateClipped

@[expose] public section

/-! Strict increase of the optimal rate. We compare the two value functions
at the crossing for the larger width, so no implicit derivative is needed.
The endpoint comparison for G also locates the off-diagonal trial. -/

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Filter Topology Wigner.Strip

variable {x s v a b z g : ℝ}

private theorem A_lt (hs : 0 < s) : A s < 1/2 := by
  have hh := diag_adm.decr le_rfl (show 0 < 2*s by positivity)
  rw [show marginal 1 1 0 = 1/2 by norm_num [marginal]] at hh
  exact hh

private theorem A_anti (hs : 0 < s) (hsv : s ≤ v) : A v ≤ A s := by
  rcases hsv.eq_or_lt with h|h
  · subst v; exact le_rfl
  exact (diag_adm.decr (show 0 ≤ 2*s by positivity) (by linarith : 2*s < 2*v)).le

theorem shift_strict (hs : 0 < s) (hx : 0 < x) (ha : x ≤ A s) : s < shift x s := by
  have hx2 : x < 2 := by linarith only [ha,A_lt hs]
  refine lt_of_le_of_ne (shift_lower hs le_rfl hx hx2 ha) ?_
  intro h
  have he := (shift_slopes hx hx2 hs).1
  rw [←h] at he
  have hm : leftSlope (E s) (E s) = marginal 1 1 s := by
    have hh := sub_pos.mpr (E_small hs)
    have hp := E_pos s
    unfold leftSlope marginal
    rw [show 1-E s*E s = (1-E s)*(1+E s) by ring]
    field_simp
  have hh : A s < marginal 1 1 s := diag_adm.decr hs.le (by linarith)
  exact hh.not_ge (by rw [←hm,he];exact ha)

private def value (x s : ℝ) :=
  pair (E (shift x s)) (E s) - x*(shift x s + s)

private def speed (x s : ℝ) := leftSlope (E s) (E (shift x s)) - x

private theorem value_der (hx : 0 < x) (hx2 : x < 2) (hs : 0 < s) :
    HasDerivAt (value x) (speed x s) s := by
  have ht := (shift_diff hx hx2 hs).hasDerivAt
  have hd := pair_der ht (hasDerivAt_id' s) (shift_eq hx hx2 hs).1 hs
  convert hd.sub ((ht.add (hasDerivAt_id' s)).const_mul x) using 1
  · rfl
  rw [(shift_slopes hx hx2 hs).1]
  unfold speed
  ring

private theorem speed_pos (hx : 0 < x) (hs : 0 < s) (ha : x ≤ A s) : 0 < speed x s := by
  have hx2 : x < 2 := by linarith only [ha,A_lt hs]
  have he := (shift_slopes hx hx2 hs).1
  have hlt := E_anti (shift_strict hs hx ha)
  have hh : E s * E (shift x s) < 1 :=
    decay.product_below_one (show 0 < s + shift x s from add_pos hs (shift_eq hx hx2 hs).1)
  unfold speed
  apply sub_pos.mpr
  refine he.ge.trans_lt ?_
  unfold leftSlope
  rw [mul_comm (E (shift x s)) (E s)]
  apply div_lt_div_of_pos_right _ (pow_pos (sub_pos.mpr hh) _)
  nlinarith only [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hh)]

theorem cross_width_strict (ha : 0 < a) (hab : a < b) (hx : 0 < x) (hb : x ≤ A b) :
    C a x < C b x := by
  have hb' := ha.trans hab
  have hx2 : x < 2 := by linarith only [hb,A_lt hb']
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (value x) (speed x) hab
    (fun _ h => (value_der hx hx2 (ha.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun _ h => value_der hx hx2 (ha.trans h.1))
  have h0 := ha.trans hs.1
  have h1 := speed_pos hx h0 (hb.trans (A_anti h0 hs.2.le))
  rw [he] at h1
  rw [shift_opt hx hx2 ha,shift_opt hx hx2 hb']
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp h1)

theorem energy_strictAnti : StrictAntiOn energy (Ioc 0 critical) := by
  intro a ha b hb hab
  have hac := hab.trans_le hb.2
  have ha' := (energy_spec ha.1 hac).1
  rcases hb.2.eq_or_lt with hbc|hbc
  · subst b
    simpa [energy] using ha'.1
  have hb' := (energy_spec hb.1 hbc).1
  have hh := cross_width_strict ha.1 hab hb'.1 hb'.2.le
  have hn : D a (energy b) < 0 := by
    have h0 := energy_zero hb.1 hbc
    unfold D at h0 ⊢
    linarith only [h0,hh]
  rcases lt_trichotomy (energy b) (energy a) with h|h|h
  · exact h
  · rw [h,energy_zero ha.1 hac] at hn
    exact False.elim (lt_irrefl _ hn)
  · have hp := single ha.1 ha'.1 h (hb'.2.le.trans (A_anti ha.1 hab.le))
      (energy_zero ha.1 hac).ge
    exact False.elim (hp.not_ge hn.le)

theorem gamma_strictMono : StrictMonoOn gamma (Ioc 0 critical) := by
  intro a ha b hb hab
  have he := energy_strictAnti ha hb hab
  have hx := (energy_spec ha.1 (hab.trans_le hb.2)).1
  have hy : 0 ≤ energy b := by
    rcases hb.2.eq_or_lt with h|h
    · subst b; simp [energy]
    exact (energy_spec hb.1 h).1.1.le
  obtain ⟨p,hp,_,he'⟩ := low_optimizer hx.1 (hx.2.trans (A_lt ha.1))
  have hh : diagPay p - energy b * p ≤ halfJ (energy b) :=
    trial (diag_adm.bound _) le_rfl hy hp.le
  rw [gamma,gamma,cost_eq hx.1.le,cost_eq hy]
  linarith only [he',hh,mul_lt_mul_of_pos_right he hp]

#print axioms gamma_strictMono

end Wigner.Fock.Rate

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Filter Topology Wigner.Strip

variable {x s z g : ℝ}

theorem below_crossing (hs : 0 < s) (hc : s < critical) (hx : 0 < x)
    (he : x < energy s) : C s x < halfJ x := by
  by_contra! h
  have hp := single hs hx he (energy_spec hs hc).1.2.le (sub_nonneg.mpr h)
  exact hp.ne' (energy_zero hs hc)

/-- The comparison at the two endpoints forces the slope at q=0 to be nonnegative. -/
private theorem gain_zero (hs : 0 < s) (hc : s < critical) (hx : 0 < x)
    (he : x < energy s) : 0 ≤ gain x s 0 := by
  have hxA := he.trans (energy_spec hs hc).1.2
  have hx2 : x < 2 := by linarith only [hxA,A_lt hs]
  obtain ⟨p,hp,hpx,hjp⟩ := J_opt hs hx hxA.le
  have hp' : 2*s < p := lt_of_le_of_ne hp (by
    intro h; subst p; exact hxA.ne hpx.symm)
  have h0 : G x s 0 < G x s (p-2*s) := by
    rw [G_left hs hx hx2]
    exact (below_crossing hs hc hx he).trans_le (G_right hs hx hx2 hp hjp)
  obtain ⟨q,hq,h⟩ := exists_hasDerivAt_eq_slope (G x s) (gain x s) (sub_pos.mpr hp')
    (fun _ h => (G_der hx hx2 hs h.1).continuousAt.continuousWithinAt)
    (fun _ h => G_der hx hx2 hs h.1.le)
  have hq' : 0 < gain x s q := by
    rw [h]
    exact div_pos (sub_pos.mpr h0) (by linarith)
  have hh := (gain_level hx hx2 hs hq.1.le).mp hq'.le
  exact (gain_level hx hx2 hs le_rfl).mpr (hh.trans
    (level_decr (exp_pos _) (exp_lt_one_iff.mpr (by linarith)) le_rfl hq.1))

theorem trial_slope_gt (hs : 0 < s) (hc : s < critical) (hx : 0 < x)
    (he : x < energy s) : 1/2 < leftSlope (E s) (E (shift x s)) := by
  obtain ⟨z,hxz,hz⟩ := exists_between he
  have h2 : energy s < 2 := by linarith only [(energy_spec hs hc).1.2,A_lt hs]
  have hU := E_pos s
  have hU' := E_small hs
  obtain ⟨hb,_,hxb⟩ := root_eq hx (he.trans h2) hU hU'
  obtain ⟨hb',hb'',hzb⟩ := root_eq (hx.trans hxz) (hz.trans h2) hU hU'
  have hlt : root x (E s) < root z (E s) := by
    by_contra! h
    have hden : normDen (root z (E s)) (E s) ≤ normDen (root x (E s)) (E s) := by
      unfold normDen
      gcongr
    have hd : 0 < normDen (root z (E s)) (E s) :=
      add_pos (sub_pos.mpr hU') (mul_pos hb' hU)
    have h' := mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
      hden hd.le (by positivity)
    rw [hxb,hzb] at h'
    exact hxz.not_ge h'
  have hg := gain_zero hs hc (hx.trans hxz) hz
  rw [gain,zero_add,show marginal 1 1 0 = 1/2 by norm_num [marginal]] at hg
  rw [(shift_slopes hx (he.trans h2) hs).2]
  have hsq : (1-root z (E s))^2 < (1-root x (E s))^2 :=
    pow_lt_pow_left₀ (sub_lt_sub_left hlt _) (sub_pos.mpr hb'').le (by norm_num)
  exact lt_of_le_of_lt (sub_nonneg.mp hg)
    (mul_lt_mul_of_pos_left hsq (mul_pos (by norm_num) hU))

/-- The two strictly separated rates for the subcritical lower bound.
The first rate may be chosen above Γ(s), since the trial lies to the left
of the crossing. -/
theorem rate_trial (hs : 0 < s) (hc : s < critical) (hg : gamma s < g) :
    ∃ x g' : ℝ, 0 < x ∧ x < energy s ∧ gamma s < g' ∧
      2*crossCost s x < g' ∧ g' < min (cost 1 x) g := by
  have hE := (energy_spec hs hc).1
  have hγ : gamma s = 2 * C s (energy s) := by
    rw [gamma,cost_eq hE.1.le,sub_eq_zero.mp (energy_zero hs hc)]
  have hcont : ContinuousWithinAt (C s) (Ici 0) (energy s) :=
    env_cont ((cross_adm hs).bound _) hs.le _ hE.1.le
  have hh : ∀ᶠ x in 𝓝 (energy s), 2*C s x < g :=
    ((hcont.continuousAt (Ici_mem_nhds hE.1)).tendsto.const_mul 2).eventually
      (gt_mem_nhds (hγ.symm.trans_lt hg))
  have htrial : ∀ᶠ x in 𝓝[<] (energy s), 0 < x ∧ x < energy s ∧ 2*C s x < g := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hE.1),self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds hh] with x hx he h using ⟨hx,he,h⟩
  obtain ⟨x,hx,he,h⟩ := htrial.exists
  have hlt : 2*C s x < cost 1 x := by
    rw [cost_eq hx.le]
    exact mul_lt_mul_of_pos_left (below_crossing hs hc hx he) (by norm_num)
  obtain ⟨g',h0,h1⟩ := exists_between (lt_min hlt h)
  have hn : C s (energy s) ≤ C s x :=
    env_anti ((cross_adm hs).bound _) hs.le hx.le he.le
  refine ⟨x,g',hx,he,?_,?_,h1⟩
  · linarith only [hn,hγ,h0]
  · rw [crossCost_eq hs ⟨hx.le,(he.trans hE.2).le⟩]
    exact h0

#print axioms rate_trial
#print axioms trial_slope_gt

end Wigner.Fock.Rate

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Filter Topology Wigner.Strip

variable {s x t g : ℝ}

private theorem E_sq (u : ℝ) : E u = exp (-u)^2 := by
  unfold E
  rw [show -2*u = -u + -u by ring,exp_add,sq]

private theorem sinh_pos_rate (hu : 0 < s) : 0 < sinh s := by
  rw [Real.sinh_eq]
  exact div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) (by norm_num)

private theorem sinh_sq_rate (u : ℝ) : sinh u ^2 = (1-E u)^2/(4*E u) := by
  have h := exp_pos u
  rw [E_sq,Real.sinh_eq,exp_neg]
  field_simp
  ring

theorem pair_sinh (ht : 0 < t) (hs : 0 < s) :
    pair (decay.E t) (decay.E s) = 2 * sinh t * sinh s / sinh (t+s) := by
  change pair (E t) (E s) = _
  have h1 := exp_pos t
  have h2 := exp_pos s
  have hU : 1-E t*E s ≠ 0 := (sub_pos.mpr (show E t*E s < 1 from
    decay.product_below_one (add_pos ht hs))).ne'
  unfold pair
  rw [div_eq_div_iff hU (sinh_pos_rate (add_pos ht hs)).ne',E_sq,E_sq,Real.sinh_eq,Real.sinh_eq,Real.sinh_eq,exp_add,
    exp_neg,exp_neg,exp_neg,exp_add]
  field_simp

theorem slope_sinh (ht : 0 < t) (hs : 0 < s) :
    leftSlope (E t) (E s) = 2 * sinh s ^2 / sinh (t+s)^2 := by
  have h1 := E_pos t
  have h2 := E_pos s
  have hU : 1-E t*E s ≠ 0 := (sub_pos.mpr (show E t*E s < 1 from
    decay.product_below_one (add_pos ht hs))).ne'
  unfold leftSlope
  rw [div_eq_div_iff (pow_ne_zero 2 hU) (pow_ne_zero 2 (sinh_pos_rate (add_pos ht hs)).ne'),
    sinh_sq_rate,sinh_sq_rate,show E (t+s) = E t * E s from decay.add _ _]
  field_simp

theorem optimizer_sinh (hs : 0 < s) (hx : 0 < x) (hx' : x < 2) :
    sinh (shift x s+s) = √(2/x)*sinh s := by
  have ht := (shift_eq hx hx' hs).1
  have h1 := sinh_pos_rate (add_pos ht hs)
  have h2 := sinh_pos_rate hs
  have he := (shift_slopes hx hx' hs).1
  rw [slope_sinh ht hs,div_eq_iff (pow_ne_zero 2 h1.ne')] at he
  have hh : (√(2/x)*sinh s)^2 = sinh (shift x s+s)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    linarith only [he]
  exact (sq_eq_sq₀ h1.le (by positivity)).mp hh.symm

theorem optimizer_second (hs : 0 < s) (hx : 0 < x) (hx' : x < 2) :
    leftSlope (E s) (E (shift x s)) =
      2 * (cosh s - √(sinh s ^2 + x/2))^2 := by
  have h := exp_pos (-s)
  have he : cosh s = (1+E s)/(2*exp (-s)) := by
    have hh := exp_pos s
    rw [E_sq,Real.cosh_eq,exp_neg]
    field_simp
  have hsqrt : √(sinh s ^2 + x/2) =
      √((1-E s)^2+2*x*E s) / (2*exp (-s)) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (by have := E_pos s; positivity),
      sinh_sq_rate,E_sq]
    field_simp
    ring
  rw [(shift_slopes hx hx' hs).2,he,hsqrt]
  have hroot : (1+E s)/(2*exp (-s)) - √((1-E s)^2+2*x*E s)/(2*exp (-s)) =
      exp (-s)*(1-root x (E s)) := by
    unfold root
    rw [E_sq]
    field_simp
    ring
  rw [hroot,mul_pow,←E_sq,mul_assoc]

/-- Choice of the off-diagonal trial, including the optimizer equation and
both partial derivatives in the coordinates of the Mehler identity. -/
theorem off_diagonal_trial (hs : 0 < s) (hc : s < critical) (hg : gamma s < g) :
    ∃ x g' t y : ℝ, 0 < x ∧ x < energy s ∧ gamma s < g' ∧
      2*crossCost s x < g' ∧ g' < min (cost 1 x) g ∧
      0 < t ∧ sinh (t+s) = √(2/x)*sinh s ∧
      crossCost s x = 2*sinh t*sinh s/sinh (t+s) - x*(t+s) ∧
      HasDerivAt (fun u => pair (decay.E u) (decay.E s)) x t ∧
      HasDerivAt (fun u => pair (decay.E t) (decay.E u)) y s ∧
      y = 2 * (cosh s - √(sinh s ^2 + x/2))^2 ∧ 1/2 < y := by
  obtain ⟨x,g',hx,he,hg',hC,hg''⟩ := rate_trial hs hc hg
  have hA := he.trans (energy_spec hs hc).1.2
  have hx2 : x < 2 := by linarith only [hA,A_lt hs]
  have ht := (shift_eq hx hx2 hs).1
  refine ⟨x,g',shift x s,leftSlope (E s) (E (shift x s)),hx,he,hg',hC,hg'',ht,
    optimizer_sinh hs hx hx2,?_,?_,?_,optimizer_second hs hx hx2,trial_slope_gt hs hc hx he⟩
  · rw [crossCost_eq hs ⟨hx.le,hA.le⟩,shift_opt hx hx2 hs,← pair_sinh ht hs]
    rfl
  · have h := pair_der (hasDerivAt_id' (shift x s)) (hasDerivAt_const _ s) ht hs
    simpa only [mul_one,mul_zero,add_zero,(shift_slopes hx hx2 hs).1] using! h
  · have h := pair_der (hasDerivAt_const _ (shift x s)) (hasDerivAt_id' s) ht hs
    simpa only [mul_one,mul_zero,zero_add] using! h

#print axioms off_diagonal_trial

end Wigner.Fock.Rate
