module
public import RateEnvelope
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! Attainment and strict uniqueness of the scalar optimizer. -/

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Filter Topology

structure Admissible (k e l : ℝ) : Prop where
  pos : 0 < k
  sq : e^2 = 1
  left : 0 ≤ l
  den : ∀ t ≥ l, 0 < 1 + e * E t

variable {d k e l x : ℝ}

theorem Admissible.bound (h : Admissible k e l) (d : ℝ) (t : ℝ) (ht : l ≤ t) :
    payoff d k e t ≤ d :=
  sub_le_self _ (div_nonneg (mul_nonneg h.pos.le (E_pos _).le) (h.den _ ht).le)

theorem Admissible.der (h : Admissible k e l) (d x t : ℝ) (ht : l ≤ t) :
    HasDerivAt (fun u => payoff d k e u - x*u) (marginal k e t - x) t := by
  have hE : HasDerivAt E (E t * (-2)) t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (-2:ℝ)).exp)
  have hd := (((hE.const_mul k).div ((hE.const_mul e).const_add 1)
    (h.den t ht).ne').const_sub d).sub ((hasDerivAt_id' t).const_mul x)
  convert hd using 1
  · rfl
  unfold marginal
  ring

theorem Admissible.decr (h : Admissible k e l) {t u : ℝ} (ht : l ≤ t) (hu : t < u) :
    marginal k e u < marginal k e t := by
  have hh : E t ≤ 1 := by simpa using (E_anti.antitone (h.left.trans ht))
  have hv : E u < E t := E_anti hu
  have hmul : E t * E u < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (E_pos u).le hh) (hv.trans_le hh)
  unfold marginal
  rw [div_lt_div_iff₀ (pow_pos (h.den u (ht.trans hu.le)) _) (pow_pos (h.den t ht) _)]
  have hz := mul_pos h.pos (mul_pos (sub_pos.mpr hv) (sub_pos.mpr hmul))
  have hid : 2*k*E t * (1 + e * E u)^2 - 2*k*E u * (1 + e * E t)^2 =
      2*k*(E t - E u)*(1 - E t * E u) := by
    calc _ = 2*k*(E t - E u)*(1 - e^2 * E t * E u) := by ring
         _ = _ := by rw [h.sq, one_mul]
  linarith only [hid, show 0 < 2*k*(E t-E u)*(1-E t*E u) by
    rw [mul_assoc, mul_assoc]; exact mul_pos (by norm_num) hz]

theorem Admissible.solve (h : Admissible k e l) {b : ℝ} (hb : l ≤ b)
    (hx : 0 < x) (hxb : x ≤ marginal k e b) :
    ∃ t ≥ b, marginal k e t = x := by
  obtain ⟨a, ha, hx'⟩ := ((eventually_ge_atTop b).and
    ((marginal_lim k e).eventually (gt_mem_nhds hx))).exists
  have hc : ContinuousOn (marginal k e) (Icc b a) := by
    intro t ht
    have hh := (h.den t (hb.trans ht.1)).ne'
    unfold marginal E at *
    fun_prop (disch := exact pow_ne_zero _ hh)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' ha hc
    (show x ∈ Icc (marginal k e a) (marginal k e b) from ⟨hx'.le,hxb⟩)
  exact ⟨t,ht.1,he⟩

theorem Admissible.strict (h : Admissible k e l) (d : ℝ) {t u : ℝ}
    (ht : l ≤ t) (hu : l ≤ u) (he : marginal k e t = x) (hne : u ≠ t) :
    payoff d k e u - x*u < payoff d k e t - x*t := by
  let f := fun z => payoff d k e z - x*z
  have mvt {a b : ℝ} (ha : l ≤ a) (hab : a < b) :
      ∃ c ∈ Ioo a b, marginal k e c - x = (f b - f a) / (b-a) := by
    apply exists_hasDerivAt_eq_slope f (fun c => marginal k e c - x) hab
    · exact fun z hz => (h.der d x z (ha.trans hz.1)).continuousAt.continuousWithinAt
    · exact fun z hz => h.der d x z (ha.trans hz.1.le)
  change f u < f t
  rcases lt_or_gt_of_ne hne with hut|hut
  · obtain ⟨c,hc,hh⟩ := mvt hu hut
    have hp : 0 < (f t - f u) / (t-u) := by
      rw [← hh, ← he]
      exact sub_pos.mpr (h.decr (hu.trans hc.1.le) hc.2)
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hut)).mp hp)
  · obtain ⟨c,hc,hh⟩ := mvt ht hut
    have hp : (f u - f t) / (u-t) < 0 := by
      rw [← hh, ← he]
      exact sub_neg.mpr (h.decr ht hc.1)
    have hh' := (div_lt_iff₀ (sub_pos.mpr hut)).mp hp
    linarith only [hh']

theorem Admissible.opt (h : Admissible k e l) (d : ℝ) {t : ℝ}
    (ht : l ≤ t) (he : marginal k e t = x) :
    envelope (payoff d k e) l x = payoff d k e t - x*t := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨t,ht,rfl⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  by_cases hu' : u = t
  · subst u; exact le_rfl
  exact (h.strict d ht hu he hu').le

end Wigner.Fock.Rate
