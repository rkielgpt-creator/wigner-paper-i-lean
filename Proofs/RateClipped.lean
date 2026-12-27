module
public import RateTilt

@[expose] public section

/-! Two-variable truncated Mehler comparison at a subcritical strip width.
The output includes a lower bound on both trial times. -/

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Wigner.Strip

variable {s x y p q u d : ℝ}

theorem low_optimizer (hx : 0 < x) (hx' : x < 1/2) :
    ∃ p > 0, marginal 1 1 p = x ∧ halfJ x = diagPay p - x*p := by
  have he : marginal 1 1 0 = 1/2 := by norm_num [marginal]
  obtain ⟨p,hp,he'⟩ := diag_adm.solve le_rfl hx (hx'.le.trans he.ge)
  exact ⟨p,lt_of_le_of_ne hp (by intro h; subst p; linarith),he',diag_adm.opt _ hp he'⟩

theorem any_optimizer (hy : 0 < y) :
    ∃ q ≥ 0, halfJ y = diagPay q - y*q := by
  rcases lt_or_ge y (1/2) with h|h
  · obtain ⟨q,hq,_,he⟩ := low_optimizer hy h
    exact ⟨q,hq.le,he⟩
  have he : marginal 1 1 0 = 1/2 := by norm_num [marginal]
  have h1 : halfJ (1/2) = diagPay 0 - (1/2)*0 := diag_adm.opt _ le_rfl he
  have h2 : halfJ y ≤ halfJ (1/2) := env_anti (diag_adm.bound _) le_rfl (by norm_num) h
  have h3 : diagPay 0 - y*0 ≤ halfJ y := trial (diag_adm.bound _) le_rfl hy.le le_rfl
  exact ⟨0,le_rfl,by linarith only [h1,h2,h3]⟩

theorem avg_pay (hp : 0 < p) (hq : 0 ≤ q) :
    diagPay p + diagPay q ≤ pair (E ((p+q)/2)) (E ((p+q)/2)) := by
  have h1 : E p * E q < 1 := decay.product_below_one (by linarith)
  have h2 : E ((p+q)/2) * E ((p+q)/2) = E p * E q := by
    rw [←sq,←E_double, show 2*((p+q)/2) = p+q by ring]
    exact decay.add _ _
  have h := balanced (E_pos p).le (E_pos q).le h1 h2
  have he (t : ℝ) : slope (E t) = 2*diagPay t := (slope_eq t).trans (diag_pay t)
  rw [he,he] at h
  linarith only [h]

theorem shift_lower (hs : 0 < s) (hu : s ≤ u) (hx : 0 < x) (hx' : x < 2) (ha : x ≤ A s) :
    s ≤ shift x u := by
  have hu' := hs.trans_le hu
  have hT : u ≤ shift x u + u := le_add_of_nonneg_left (shift_eq hx hx' hu').1.le
  have hU := E_pos u
  have hS := E_pos s
  have hSU : E s * E u < 1 := decay.product_below_one (by linarith)
  have he (t : ℝ) : marginal (K u) (-1) (t+u) = leftSlope (E t) (E u) := by
    unfold marginal K leftSlope
    rw [show E (t+u) = E t * E u from decay.add _ _,neg_one_mul,←sub_eq_add_neg]
    field_simp
  have hlt : marginal 1 1 s < marginal (K u) (-1) (s+u) ∨
      marginal 1 1 s = marginal (K u) (-1) (s+u) := by
    apply lt_or_eq_of_le
    rw [he]
    unfold marginal leftSlope
    rw [one_mul,mul_one,div_le_div_iff₀ (by positivity) (pow_pos (sub_pos.mpr hSU) _)]
    have hh : 1-E s*E u ≤ (1-E u)*(1+E s) := by linarith [E_anti.antitone hu]
    have hsq := pow_le_pow_left₀ (sub_pos.mpr hSU).le hh 2
    rw [mul_pow] at hsq
    rw [mul_assoc (2*E s)]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  by_contra! hn
  have h0 := (cross_adm hu').decr hT (show shift x u + u < s + u by linarith)
  rw [he (shift x u), (shift_slopes hx hx' hu').1] at h0
  have h1 : A s < marginal 1 1 s := diag_adm.decr hs.le (by linarith)
  exact ((le_of_lt_or_eq hlt).trans_lt h0).not_ge (ha.trans h1.le)

end Wigner.Fock.Rate

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Wigner.Strip

variable {s x y p q d : ℝ}

theorem G_left (hs : 0 < s) (hx : 0 < x) (hx' : x < 2) :
    G x s 0 = C s x := by
  have h0 : diagPay 0 = 0 := by norm_num [diagPay,payoff]
  rw [G,zero_add,h0,sub_zero,shift_opt hx hx' hs]

theorem G_right (hs : 0 < s) (hx : 0 < x) (hx' : x < 2) (hp : 2*s ≤ p)
    (hj : halfJ x = diagPay p - x*p) : halfJ x ≤ G x s (p-2*s) := by
  let q := p-2*s
  let u := q+s
  have hq : 0 ≤ q := sub_nonneg.mpr hp
  have hu : 0 < u := add_pos_of_nonneg_of_pos hq hs
  have havg := avg_pay (show 0 < p by linarith) hq
  rw [show (p+q)/2=u by unfold u q; ring] at havg
  have htest : crossPay u (u+u) - x*(u+u) ≤ C u x :=
    trial ((cross_adm hu).bound _) hu.le hx.le (by linarith)
  have he : pair (E u) (E u) = crossPay u (u+u) := pair_pay hu hu.le
  rw [←he, shift_opt hx hx' hu] at htest
  change halfJ x ≤ pair (E (shift x u)) (E u) - x * (shift x u + s) - diagPay q
  have hlin : u+s = p := by unfold u q;ring
  nlinarith only [havg,htest,hj,congrArg (x * ·) hlin]

theorem clipped_trial (hs : 0 < s) (hc : s < critical) (hx : 0 < x)
    (hxy : x ≤ y) (hp : 0 < p) (hpx : marginal 1 1 p = x)
    (hp' : halfJ x = diagPay p - x*p) (hq : 0 ≤ q) (hq' : halfJ y = diagPay q - y*q) :
    ∃ t u : ℝ, min s (p/2) ≤ t ∧ min s (p/2) ≤ u ∧
      min (halfJ x) (halfJ (energy s)) + halfJ y ≤
        pair (E t) (E u) - x*t - y*u + s*(y-x) := by
  have hm := min_le_left (halfJ x) (halfJ (energy s))
  rcases le_or_gt (p-q) (2*s) with h|h
  · have hu : min s (p/2) ≤ (p+q)/2 := (min_le_right _ _).trans (by linarith)
    refine ⟨(p+q)/2,(p+q)/2,hu,hu,?_⟩
    have hl := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h)
    nlinarith only [hl,hp',hq',hm,avg_pay hp hq]
  have ha : x ≤ A s := hpx.ge.trans (diag_adm.decr (by positivity : 0 ≤ 2*s)
    (show 2*s < p by linarith)).le
  have hx' : x < 2 := by
    have h1 : x < marginal 1 1 0 := hpx.ge.trans_lt (diag_adm.decr le_rfl hp)
    norm_num [marginal] at h1
    linarith only [h1]
  have h0 : min (halfJ x) (halfJ (energy s)) ≤ G x s 0 := by
    rw [G_left hs hx hx']
    exact truncation hs (energy_spec hs hc).1.1 (energy_zero hs hc) ⟨hx.le,ha⟩
  have h1 := hm.trans (G_right hs hx hx' (by linarith : 2*s ≤ p) hp')
  have h2 := (le_min h0 h1).trans (G_min hx hx' hs hq (show q ≤ p-2*s by linarith))
  have hu : s ≤ q+s := by linarith
  refine ⟨shift x (q+s),q+s,(min_le_left _ _).trans (shift_lower hs hu hx hx' ha),
      (min_le_left _ _).trans hu,?_⟩
  unfold G at h2
  linarith only [h2,hq']

/-- The truncated two-variable comparison. At energies bounded away from one half
the two trial times admit a positive lower bound independent of both energies. -/
theorem rate_cost (hs : 0 < s) (hc : s < critical) (hx : 0 < x) (hxy : x ≤ y)
    (hx' : x < 1/2) :
    ∃ t u : ℝ, 0 < t ∧ 0 < u ∧
      (∀ d : ℝ, 0 < d → d ≤ s → x ≤ A d → d ≤ t ∧ d ≤ u) ∧
      (min (cost 1 x) (gamma s) + cost 1 y)/2 ≤
        pair (decay.E t) (decay.E u) - x*t - y*u + s*(y-x) := by
  obtain ⟨p,hp,hpx,hp'⟩ := low_optimizer hx hx'
  obtain ⟨q,hq,hq'⟩ := any_optimizer (hx.trans_le hxy)
  obtain ⟨t,u,ht,hu,h⟩ := clipped_trial hs hc hx hxy hp hpx hp' hq hq'
  have hm : 0 < min s (p/2) := lt_min hs (by positivity)
  refine ⟨t,u,hm.trans_le ht,hm.trans_le hu,?_,?_⟩
  · intro d hd hds hA
    have hdp : d ≤ p/2 := by
      by_contra! hn
      have hh : A d < x := (diag_adm.decr hp.le (show p < 2*d by linarith)).trans_eq hpx
      exact hh.not_ge hA
    exact ⟨(le_min hds hdp).trans ht,(le_min hds hdp).trans hu⟩
  · rw [gamma,cost_eq hx.le,cost_eq (hx.le.trans hxy),cost_eq (energy_spec hs hc).1.1.le,
      ←mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    change _ ≤ pair (E t) (E u) - x*t - y*u + s*(y-x)
    linarith only [h]

end Wigner.Fock.Rate
