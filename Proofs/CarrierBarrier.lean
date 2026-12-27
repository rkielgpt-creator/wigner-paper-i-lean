module
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
Local decay of an entire transform from an exponentially small real trace.
On either closed half-disk the holomorphic multiplier has real exponent
proportional to the negative of x² - y² + 2r |y|. This avoids taking
the logarithm of a possibly vanishing function.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Filter Set Metric Topology

private def cap (r k : ℝ) := {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ k*z.im}

private theorem cap_boundary {r k : ℝ} {z : ℂ} (hz : z ∈ frontier (cap r k)) :
    ‖z‖ ≤ r ∧ 0 ≤ k*z.im ∧ (‖z‖ = r ∨ k*z.im = 0) := by
  have hc : IsClosed (cap r k) :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))
  obtain ⟨h1,h2⟩ := (show z ∈ cap r k from hc.closure_eq ▸ hz.1)
  refine ⟨h1,h2,?_⟩
  by_contra! h
  have h3 := lt_of_le_of_ne h1 h.1
  have h4 := lt_of_le_of_ne h2 (Ne.symm h.2)
  apply hz.2
  apply mem_interior_iff_mem_nhds.mpr
  have hb : ∀ᶠ w : ℂ in 𝓝 z, ‖w‖ < r :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds h3)
  have hp : ∀ᶠ w : ℂ in 𝓝 z, 0 < k*w.im :=
    (continuous_const.mul Complex.continuous_im).continuousAt.eventually (lt_mem_nhds h4)
  filter_upwards [hb,hp] with w hw hw' using ⟨hw.le,hw'.le⟩

private def barrier (k : ℝ) (z : ℂ) := z*z - (k:ℂ)*z*Complex.I

private theorem barrier_re (k : ℝ) (z : ℂ) :
    (barrier k z).re = z.re^2-z.im^2+k*z.im := by
  simp [barrier,Complex.mul_re,Complex.mul_im,sq]

private theorem arc_bound {r k : ℝ} {z : ℂ} (hr : 0 < r)
    (hk : k = 2*r ∨ k = -(2*r)) (hz : ‖z‖ = r) (hside : 0 ≤ k*z.im) :
    r^2 ≤ (barrier k z).re := by
  have him : |z.im| ≤ r := (Complex.abs_im_le_norm _).trans hz.le
  have he : z.re*z.re + z.im*z.im = r^2 := by
    rw [← Complex.normSq_apply,←Complex.sq_norm,hz]
  have hh : 2*z.im^2 ≤ k*z.im := by
    rcases hk with e|e
    · subst k
      have hp : 0 ≤ z.im := nonneg_of_mul_nonneg_right hside (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right (abs_le.mp him).2 hp]
    · subst k
      have hp : 0 ≤ -z.im := nonneg_of_mul_nonneg_right
        (show 0 ≤ 2*r*(-z.im) by linarith only [hside]) (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right
        (show -z.im ≤ r by linarith only [(abs_le.mp him).1]) hp]
  rw [barrier_re]
  linarith only [he,hh]

private theorem cap_estimate {r c k D C L : ℝ} {F : ℂ → ℂ}
    (hr : 0 < r) (hk : k = 2*r ∨ k = -(2*r))
    (hD : 0 < D) (hd : D*r^2 = r^2 + 2*r + c)
    (hC : 0 < C) (hL : 0 < L) (hF : Differentiable ℂ F)
    (hreal : ∀ x : ℝ, |x| ≤ r → ‖F x‖ ≤ C * Real.exp (-c*L))
    (hall : ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (L * (z.im^2 + 2*z.im)))
    {w : ℂ} (hw : w ∈ cap r k) :
    ‖F w‖ ≤ C * Real.exp ((-c + D*(barrier k w).re)*L) := by
  let G := fun z => F z * Complex.exp (((-L*D:ℝ):ℂ)*barrier k z)
  have hG : Differentiable ℂ G := by
    unfold G barrier
    fun_prop
  have hn (z : ℂ) : ‖G z‖ = ‖F z‖ * Real.exp (-L*D*(barrier k z).re) := by
    rw [show G z = F z * Complex.exp (((-L*D:ℝ):ℂ)*barrier k z) from rfl,
      norm_mul,Complex.norm_exp,Complex.re_ofReal_mul]
  have hb : Bornology.IsBounded (cap r k) := by
    apply (isBounded_closedBall (x:=(0:ℂ)) (r:=r)).subset
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact hz.1
  have hbound : ‖G w‖ ≤ C * Real.exp (-c*L) := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hb hG.diffContOnCl ?_
      (subset_closure hw)
    intro z hz
    obtain ⟨h1,h2,h3⟩ := cap_boundary hz
    rw [hn]
    rcases h3 with h|h
    · have hm := arc_bound hr hk h h2
      have him : |z.im| ≤ r := (Complex.abs_im_le_norm _).trans h1
      have hu : z.im^2 + 2*z.im ≤ r^2 + 2*r := by
        have hsq := pow_le_pow_left₀ (abs_nonneg z.im) him 2
        rw [sq_abs] at hsq
        linarith only [hsq,(abs_le.mp him).2]
      apply le_trans (mul_le_mul_of_nonneg_right (hall z) (Real.exp_pos _).le)
      rw [mul_assoc,←Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.exp_le_exp.mpr
      have hle : z.im^2 + 2*z.im + c ≤ D*(barrier k z).re := by
        linarith only [hu,hd,mul_le_mul_of_nonneg_left hm hD.le]
      linarith only [mul_le_mul_of_nonneg_left hle hL.le]
    · have hk0 : k ≠ 0 := by rcases hk with e|e <;> linarith
      have hz0 : z.im = 0 := (mul_eq_zero.mp h).resolve_left hk0
      have he : (z.re:ℂ) = z := Complex.ext rfl (by simp [hz0])
      have hre := hreal z.re ((Complex.abs_re_le_norm _).trans h1)
      rw [he] at hre
      have hp : 0 ≤ (barrier k z).re := by
        rw [barrier_re,hz0]
        simpa using sq_nonneg z.re
      have hneg : -L*D*(barrier k z).re ≤ 0 := by
        rw [neg_mul,neg_mul]
        exact neg_nonpos.mpr (by positivity)
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hneg)).trans hre
  rw [hn] at hbound
  apply (le_div_iff₀ (Real.exp_pos (-L*D*(barrier k w).re))).mpr hbound |>.trans
  rw [mul_div_assoc,←Real.exp_sub]
  exact le_of_eq (by congr 2; ring)

theorem disk_gain {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < min 1 r ∧ ∀ (F : ℂ → ℂ) (C L : ℝ),
    0 < C → 0 < L → Differentiable ℂ F →
    (∀ x : ℝ, |x| ≤ r → ‖F x‖ ≤ C * Real.exp (-c*L)) →
    (∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (L * (z.im^2 + 2*z.im))) →
    ∀ z : ℂ, ‖z‖ < ρ → ‖F z‖ ≤ C * Real.exp (-(c/2)*L) := by
  let D := (r^2 + 2*r + c)/r^2
  have hD : 0 < D := by unfold D; positivity
  have hd : D*r^2 = r^2+2*r+c := div_mul_cancel₀ _ (by positivity)
  have hsmall (k : ℝ) : ∀ᶠ z : ℂ in 𝓝 0, D*(barrier k z).re < c/2 := by
    have hcont : ContinuousAt (fun z => D*(barrier k z).re) 0 := by
      unfold barrier; fun_prop
    exact hcont.eventually (gt_mem_nhds
      (show D*(barrier k 0).re < c/2 by simpa [barrier] using half_pos hc))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ((hsmall (2*r)).and (hsmall (-(2*r))))
  let ρ := min ε (min 1 r) / 2
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hlt : ρ < min ε (min 1 r) := half_lt_self (by positivity)
  have hr' := hlt.trans_le (min_le_right _ _)
  refine ⟨ρ,hρ,hr',?_⟩
  intro F C L hC hL hF hreal hall z hz
  have hzs : z ∈ ball (0:ℂ) ε := by
    rw [mem_ball,dist_zero_right]
    exact hz.trans (hlt.trans_le (min_le_left _ _))
  have hz' := hz.le.trans (hr'.le.trans (min_le_right _ _))
  have bound (k : ℝ) (hk : k = 2*r ∨ k = -(2*r)) (hside : 0 ≤ k*z.im)
      (hmid : D*(barrier k z).re < c/2) : ‖F z‖ ≤ C * Real.exp (-(c/2)*L) := by
    refine (cap_estimate hr hk hD hd hC hL hF hreal hall
      (show z ∈ cap r k from ⟨hz',hside⟩)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hmid]) hL.le)
  rcases le_total 0 (2*r*z.im) with h|h
  · exact bound _ (Or.inl rfl) h (hball hzs).1
  · exact bound _ (Or.inr rfl) (by linarith only [h]) (hball hzs).2

#print axioms disk_gain

end Wigner.NegativeCorrection
