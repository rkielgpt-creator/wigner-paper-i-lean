module
public import RateMonotone
public import RateLocalize

@[expose] public section

/-!
The sharp subcritical witnesses at the level of the unperturbed matrix.
The two inequalities on the actions leave a fixed positive margin d
for the radial perturbation and for polynomial factors in the determinant.
-/
noncomputable section
namespace Wigner.Fock.Rate
open Real Filter Topology Set Wigner.Strip

variable {s g : ℝ}

theorem subcritical_indices (hs : 0 < s) (hc : s < critical) (hg : gamma s < g) :
    ∃ g' t p d B : ℝ, 0 < g' ∧ g' < g ∧ 0 < t ∧ 0 < p ∧ 0 < d ∧ 0 < B ∧
      ∀ᶠ R : ℝ in atTop, ∃ j m : ℕ, j < m ∧ Even (m-j) ∧
        (m:ℝ)+1 ≤ B*R^2 ∧ d*R^2 ≤ (m:ℝ)-j ∧
        (g'+d)*R^2 ≤ tanh p*R^2-2*p*j ∧
        2*(tiltAction t s+3*d)*R^2-2*(t+s)*j ≤ (g'-d)*R^2 ∧
        exp (-(tiltAction t s+d)*R^2+t*j+s*m) ≤ ‖cross 1 R j m‖ := by
  obtain ⟨x,g',t,y,hx,hE,hg0,hC,hg',ht,_,he,h₁,h₂,_,hy⟩ := off_diagonal_trial hs hc hg
  have hpos := (gamma_bound hs hc).1.trans hg0
  have hgap := (lt_min_iff.mp hg').1
  have hA : A s < 1/2 := by
    have hh := diag_adm.decr le_rfl (show 0 < 2*s by positivity)
    rw [show marginal 1 1 0 = 1/2 by norm_num [marginal]] at hh
    exact hh
  have hxy := ((hE.trans (energy_spec hs hc).1.2).trans hA).trans hy
  have hact : 2*(tiltAction t s - x*(t+s)) < g' := by
    rw [he,← pair_sinh ht hs] at hC
    exact hC
  obtain ⟨p,hp,_,hp'⟩ := low_optimizer hx
    ((hE.trans (energy_spec hs hc).1.2).trans hA)
  have hj : g' < tanh p-2*p*x := by
    rw [cost_eq hx.le,hp'] at hgap
    rw [diag_pay]
    linarith only [hgap]
  have ha : ∀ᶠ d : ℝ in 𝓝[>] 0, g'+d < tanh p-2*p*(x+d) := by
    have h : ContinuousWithinAt (fun d => tanh p-2*p*(x+d)-(g'+d)) (Ioi 0) 0 := by fun_prop
    have h' := h (Ioi_mem_nhds (show 0 < tanh p-2*p*(x+0)-(g'+0) by linarith only [hj]))
    filter_upwards [h'] with d hd using sub_pos.mp hd
  have hb : ∀ᶠ d : ℝ in 𝓝[>] 0, 2*(tiltAction t s+3*d)-2*(t+s)*(x-d) < g'-d := by
    have h : ContinuousWithinAt
        (fun d => g'-d-(2*(tiltAction t s+3*d)-2*(t+s)*(x-d))) (Ioi 0) 0 := by fun_prop
    have h' := h (Ioi_mem_nhds
      (show 0 < g'-0-(2*(tiltAction t s+3*0)-2*(t+s)*(x-0)) by linarith only [hact]))
    filter_upwards [h'] with d hd using sub_pos.mp hd
  have hsm : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < (y-x)/3 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show 0 < (y-x)/3 by linarith only [hxy]))] with d hd hd' using ⟨hd,hd'⟩
  obtain ⟨d,⟨hd,hd'⟩,ha',hb'⟩ := (hsm.and (ha.and hb)).exists
  have hy0 : 0 < y := hx.trans hxy
  refine ⟨g',t,p,d,y+d+1,hpos,(lt_min_iff.mp hg').2,ht,hp,hd,by positivity,?_⟩
  filter_upwards [large_even_cross_entry ht hs hx h₁ h₂ hd,eventually_ge_atTop 1] with R h hR
  obtain ⟨j,m,hev,hj,hm,hcross⟩ := h
  have hR0 := zero_lt_one.trans_le hR
  have hsep : d*R^2 ≤ (m:ℝ)-j := by
    linarith only [(abs_le.mp hm).1,(abs_le.mp hj).2,
      mul_le_mul_of_nonneg_right hd'.le (sq_nonneg R)]
  have hjm : j < m := by
    have hlt := sub_pos.mp ((mul_pos hd (sq_pos_of_pos hR0)).trans_le hsep)
    exact_mod_cast hlt
  refine ⟨j,m,hjm,?_,?_,hsep,?_,?_,hcross⟩
  · rw [Nat.even_iff] at hev ⊢
    omega
  · linarith only [(abs_le.mp hm).2,show 1 ≤ R^2 from one_le_pow₀ hR]
  · linarith only [mul_le_mul_of_nonneg_right ha'.le (sq_nonneg R),
      mul_le_mul_of_nonneg_left (abs_le.mp hj).2 hp.le]
  · linarith only [mul_le_mul_of_nonneg_right hb'.le (sq_nonneg R),
      mul_le_mul_of_nonneg_left (abs_le.mp hj).1 (add_pos ht hs).le]

#print axioms subcritical_indices
end Wigner.Fock.Rate
