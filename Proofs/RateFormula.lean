module
public import RateCrossing
public import AngularGain

@[expose] public section

/-! The crossing in the notation of the existing planar Mehler bound.
The time in crossPay is the sum of the Mehler parameters. -/

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Filter Topology Wigner.Strip

variable {s x : ℝ}

def crossCost (s x : ℝ) :=
  sSup ((fun t => pair (decay.E t) (decay.E s) - x*(t+s)) '' Ioi 0)

theorem pair_pay (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    pair (decay.E t) (decay.E s) = crossPay s (t+s) := by
  have h := E_pos s
  have he : E (t+s) = E t * E s := decay.add _ _
  have hh : 0 < 1-E t * E s := by rw [←he]; exact sub_pos.mpr (E_small (by linarith))
  change pair (E t) (E s) = _
  unfold pair crossPay payoff K
  rw [he,neg_one_mul,← sub_eq_add_neg]
  field_simp
  ring

theorem crossCost_eq (hs : 0 < s) (hx : x ∈ Icc 0 (A s)) : crossCost s x = C s x := by
  have upper (t : ℝ) (ht : 0 < t) : pair (decay.E t) (decay.E s) - x*(t+s) ≤ C s x := by
    rw [pair_pay hs ht.le]
    exact trial ((cross_adm hs).bound _) hs.le hx.1 (by linarith)
  have lower (t : ℝ) (ht : s < t) : crossPay s t - x*t ≤ crossCost s x := by
    have ht' := sub_pos.mpr ht
    unfold crossCost
    have hmem : crossPay s t - x*t ∈
        (fun r => pair (decay.E r) (decay.E s) - x*(r+s)) '' Ioi 0 := by
      refine ⟨t-s,ht',?_⟩
      dsimp only
      rw [pair_pay hs ht'.le,sub_add_cancel]
    refine le_csSup ⟨C s x,?_⟩ hmem
    rintro _ ⟨u,hu,rfl⟩
    exact upper u hu
  refine le_antisymm (csSup_le ((nonempty_Ioi (a:=(0:ℝ))).image _) ?_) ?_
  · rintro _ ⟨u,hu,rfl⟩
    exact upper u hu
  · rcases hx.1.eq_or_lt with h|h
    · subst x
      rw [C_zero hs]
      apply le_of_tendsto (show Tendsto (crossPay s) atTop (𝓝 (1-E s)) from payoff_lim _ _ _)
      filter_upwards [eventually_gt_atTop s] with t ht
      simpa using lower t ht
    obtain ⟨t,ht,_,he⟩ := C_opt hs h hx.2
    exact he.le.trans (lower t ht)

theorem diag_pay (t : ℝ) : tanh t = 2*diagPay t := by
  rw [← slope_eq]
  change (1-E t)/(1+E t) = _
  unfold diagPay payoff
  rw [one_mul]
  have := E_pos t
  field_simp
  ring

theorem cost_eq (hx : 0 ≤ x) : cost 1 x = 2 * halfJ x := by
  have upper (t : ℝ) (ht : 0 ≤ t) : 1*tanh t - 2*x*t ≤ 2*halfJ x := by
    rw [diag_pay]
    have h : diagPay t - x*t ≤ halfJ x := trial (diag_adm.bound _) le_rfl hx ht
    linarith only [h]
  apply le_antisymm
  · apply csSup_le ((nonempty_Ici (a:=(0:ℝ))).image _)
    rintro _ ⟨u,hu,rfl⟩
    exact upper _ hu
  · have h : halfJ x ≤ cost 1 x / 2 := by
      apply env_le
      intro t ht
      have hh : 1*tanh t - 2*x*t ≤ cost 1 x := by
        refine le_csSup ⟨2*halfJ x,?_⟩ (mem_image_of_mem _ (mem_Ici.mpr ht))
        rintro _ ⟨u,hu,rfl⟩
        exact upper _ hu
      rw [diag_pay] at hh
      linarith only [hh]
    linarith only [h]

theorem A_cosh (s : ℝ) : A s = 1/(2 * cosh (2*s)^2) := by
  unfold A marginal E
  generalize ht : 2*s = t
  rw [show -2*t = -t+-t by ring,exp_add,Real.cosh_eq,exp_neg]
  have := exp_pos t
  field_simp


theorem sharp_crossing (hs : 0 < s) (hc : s < critical) :
    ∃! x, x ∈ Ioo 0 (A s) ∧ 2*crossCost s x = cost 1 x := by
  have h0 : 2 * E critical = 1 := critical_eq
  have he : 1/2 < E s := by linarith only [E_anti hc,h0]
  have hi (t : ℝ) (ht : t ∈ Ioo 0 (A s)) :
      2*crossCost s t = cost 1 t ↔ D s t = 0 := by
    rw [crossCost_eq hs (Ioo_subset_Icc_self ht), cost_eq ht.1.le,D]
    constructor <;> intro h <;> linarith
  obtain ⟨x,⟨hx,hx'⟩,h⟩ := crossing hs he
  refine ⟨x,⟨hx,(hi _ hx).mpr hx'⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  exact h y ⟨hy,(hi _ hy).mp hy'⟩

theorem sharp_comparison (hs : 0 < s) (hx : x ∈ Ioo 0 (A s))
    (he : 2*crossCost s x = cost 1 x) :
    0 < cost 1 x ∧ cost 1 x < 2 * (1 - exp (-2*s)) ∧
      ∀ y ∈ Icc 0 (A s), min (cost 1 y) (cost 1 x) ≤ 2 * crossCost s y := by
  rw [crossCost_eq hs (Ioo_subset_Icc_self hx),cost_eq hx.1.le] at he
  have hd : D s x = 0 := by unfold D; linarith only [he]
  obtain ⟨h0,h1⟩ := strict_bounds hs hx hd
  rw [cost_eq hx.1.le]
  unfold E at h1
  refine ⟨by linarith, by linarith, ?_⟩
  intro y hy
  rw [cost_eq hy.1,crossCost_eq hs hy,←mul_min_of_nonneg _ _ (show (0:ℝ) ≤ 2 by norm_num)]
  exact mul_le_mul_of_nonneg_left (truncation hs hx.1 hd hy) (by norm_num)

end Wigner.Fock.Rate

noncomputable section
namespace Wigner.Fock.Rate
open Real Filter Set Topology

variable {s x : ℝ}

def energy (s : ℝ) :=
  if h : 0 < s ∧ s < critical then Classical.choose (sharp_crossing h.1 h.2).exists else 0

def gamma (s : ℝ) := cost 1 (energy s)

theorem energy_spec (hs : 0 < s) (hc : s < critical) :
    energy s ∈ Ioo 0 (A s) ∧ 2 * crossCost s (energy s) = cost 1 (energy s) := by
  unfold energy
  rw [dif_pos ⟨hs,hc⟩]
  exact Classical.choose_spec (sharp_crossing hs hc).exists

theorem energy_zero (hs : 0 < s) (hc : s < critical) : D s (energy s) = 0 := by
  obtain ⟨hx,h⟩ := energy_spec hs hc
  rw [crossCost_eq hs (Ioo_subset_Icc_self hx),cost_eq hx.1.le] at h
  unfold D
  linarith only [h]

theorem gamma_critical : gamma critical = 1 := by
  have he : energy critical = 0 := by simp [energy]
  rw [gamma,he,cost_eq le_rfl,halfJ_zero]; norm_num

theorem crit_pos : 0 < critical := by
  unfold critical
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem gamma_bound (hs : 0 < s) (hc : s < critical) :
    0 < gamma s ∧ gamma s < 2*(1-E s) := by
  obtain ⟨hx,h⟩ := energy_spec hs hc
  obtain ⟨h₀,h₁,_⟩ := sharp_comparison hs hx h
  exact ⟨h₀,h₁⟩

theorem gamma_zero : Tendsto gamma (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun t : ℝ => 2*(1-E t)) := by unfold E; fun_prop
  have ht : Tendsto (fun t : ℝ => 2*(1-E t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds crit_pos)]
      with s hs hc using (gamma_bound hs hc).1.le
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds crit_pos)]
      with s hs hc using (gamma_bound hs hc).2.le

theorem critical_gap (hx : 0 < x) (ha : x ≤ A critical) : 0 < D critical x := by
  obtain ⟨p,hp,_,hpy⟩ := J_opt crit_pos hx ha
  have hp0 : 0 < p := by linarith [crit_pos]
  have h0 : 0 ≤ poly critical 0 := by
    have hh : 2 * E critical = 1 := critical_eq
    simp only [poly,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,sub_zero]
    linarith only [hh]
  have hh := poly_middle crit_pos (E_pos p) (E_anti.antitone hp) h0 (poly_top crit_pos)
  rw [poly_pay hp0] at hh
  have hh' := pos_of_mul_pos_left hh (poly_factor hp0).le
  have hc : crossPay critical p - x*p ≤ C critical x :=
    trial ((cross_adm crit_pos).bound _) crit_pos.le hx.le (by linarith [crit_pos])
  unfold D
  linarith only [hh',hpy,hc]

end Wigner.Fock.Rate
