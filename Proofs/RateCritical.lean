module
public import RateFormula

@[expose] public section

/-! Continuity of the unique crossing and of its rate at the critical width. -/
noncomputable section
namespace Wigner.Fock.Rate
open Real Filter Set Topology

theorem energy_critical_limit : Tendsto energy (𝓝[<] critical) (𝓝 0) := by
  have ev : ∀ᶠ s : ℝ in 𝓝[<] critical, 0 < s ∧ s < critical := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds crit_pos)]
      with s hc hs using ⟨hs,hc⟩
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [ev] with s hs using ha.trans (energy_spec hs.1 hs.2).1.1
  intro b hb
  let x := min (b/2) (A critical)
  have hx : 0 < x := lt_min (by linarith) (A_pos _)
  have hxb : x < b := (min_le_left _ _).trans_lt (by linarith)
  have hA : x ≤ A critical := min_le_right _ _
  obtain ⟨r,hr,_,he⟩ := C_opt crit_pos hx hA
  have hpos := critical_gap hx hA
  rw [D,he] at hpos
  have hc : ContinuousAt (fun s => crossPay s r - x*r - halfJ x) critical := by
    have hh := (E_pos critical).ne'
    have hi := (cross_adm crit_pos).den r hr.le
    unfold crossPay payoff K E at *
    fun_prop (disch := first | exact hh | exact hi.ne')
  have ev' : ∀ᶠ s in 𝓝[<] critical, 0 < crossPay s r - x*r - halfJ x :=
    hc.continuousWithinAt (Ioi_mem_nhds hpos)
  filter_upwards [ev,ev'] with s hs hs'
  obtain ⟨hu,hv⟩ := hs
  have hC : crossPay s r - x*r ≤ C s x :=
    trial ((cross_adm hu).bound _) hu.le hx.le (hv.trans hr).le
  have hd : 0 < D s x := by unfold D; linarith only [hC,hs']
  have hh : energy s < x := by
    rcases lt_trichotomy (energy s) x with h|h|h
    · exact h
    · rw [←h,energy_zero hu hv] at hd
      exact False.elim (lt_irrefl _ hd)
    · have hn := single hu hx h (energy_spec hu hv).1.2.le hd.le
      exact False.elim (hn.ne' (energy_zero hu hv))
  exact hh.trans hxb

theorem gamma_critical_limit : Tendsto gamma (𝓝[<] critical) (𝓝 1) := by
  have hm : ∀ᶠ s : ℝ in 𝓝[<] critical, energy s ∈ Ici 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds crit_pos)]
      with s hc hs using (energy_spec hs hc).1.1.le
  have ht := tendsto_nhdsWithin_iff.mpr ⟨energy_critical_limit,hm⟩
  have hh : ContinuousWithinAt halfJ (Ici 0) 0 :=
    env_cont (diag_adm.bound (1/2)) le_rfl 0 (mem_Ici.mpr le_rfl)
  have h := (hh.tendsto.comp ht).const_mul 2
  rw [halfJ_zero,show 2*((1:ℝ)/2) = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [hm] with s hs using (cost_eq hs).symm

end Wigner.Fock.Rate
