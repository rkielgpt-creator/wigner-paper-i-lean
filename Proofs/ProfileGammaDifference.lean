module
public import GenericStripGamma

@[expose] public section

/-!
First variation of the incomplete gamma tail in the strip profile.

We control the logarithmic slope of the unnormalized density on
[A − 1, ∞), where A is the reference squared radius. A mode as large
as A + 1/2 is allowed. Beyond A + 1 the density is decreasing.
-/
noncomputable section
namespace Wigner.Oval.StripProfile
open Wigner.Strip.Generic Real Set MeasureTheory

private def logDensity (k : ℕ) (t : ℝ) : ℝ := -t + (k:ℝ)/2 * log t

private theorem gamma_exp {t : ℝ} (ht : 0 < t) (k : ℕ) :
    gammaDensity k t = exp (logDensity k t) := by
  rw [gammaDensity,logDensity,rpow_def_of_pos ht,exp_add,mul_comm (log t)]

private theorem logDensity_tangent (k : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    logDensity k u - logDensity k v ≤ ((k:ℝ)/2/v - 1) * (u-v) := by
  have h := log_le_sub_one_of_pos (div_pos hu hv)
  rw [log_div hu.ne' hv.ne'] at h
  unfold logDensity
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (k:ℝ)/2 by positivity)
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,show v * v⁻¹ * (k:ℝ) = k by rw [mul_inv_cancel₀ hv.ne',one_mul]]

private theorem logDensity_lipschitz {k : ℕ} {A u v : ℝ}
    (hA : 2 ≤ A) (hk : (k:ℝ) ≤ 2*A+1)
    (hu : A-1 ≤ u) (hv : A-1 ≤ v) :
    logDensity k u - logDensity k v ≤ 2*|u-v| := by
  have huv : 0 < u := by linarith only [hA,hu]
  have hvv : 0 < v := by linarith only [hA,hv]
  apply (logDensity_tangent k huv hvv).trans
  have hc : |(k:ℝ)/2/v - 1| ≤ 2 := by
    apply abs_le.mpr
    constructor
    · linarith only [show 0 ≤ (k:ℝ)/2/v by positivity]
    · have hh : (k:ℝ)/2/v ≤ 3 := (div_le_iff₀ hvv).mpr (by linarith only [hk,hA,hv])
      linarith only [hh]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

private theorem logDensity_max {k : ℕ} {A u : ℝ}
    (hA : 2 ≤ A) (hk : (k:ℝ) ≤ 2*A+1) (hu : A-1 ≤ u) :
    logDensity k u ≤ 2 + logDensity k A := by
  have hm : A-1 ≤ A := by linarith
  rcases le_total u (A+1) with h|h
  · have hb : |u-A| ≤ 1 := abs_le.mpr ⟨by linarith only [hu],by linarith only [h]⟩
    linarith only [logDensity_lipschitz hA hk hu hm,hb]
  · have hb : A-1 ≤ A+1 := by linarith
    have hB : 0 < A+1 := by linarith only [hA]
    have hc : (k:ℝ)/2/(A+1) ≤ 1 :=
      (div_le_iff₀ hB).mpr (by linarith only [hk])
    have hs := (logDensity_tangent k (hB.trans_le h) hB).trans
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (sub_nonneg.mpr h))
    have hd := logDensity_lipschitz hA hk hb hm
    rw [add_sub_cancel_left,abs_one] at hd
    linarith only [hs,hd]

private theorem exp_sub_le_exp_mul {u v : ℝ} :
    exp u - exp v ≤ exp u * (u-v) := by
  have hh := add_one_le_exp (v-u)
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at hh
  linarith only [hh]

private theorem density_upper_error {k : ℕ} {A u v d : ℝ}
    (hA : 2 ≤ A) (hk : (k:ℝ) ≤ 2*A+1)
    (hu : A-1 ≤ u) (hv : A-1 ≤ v) (hd : |u-v| ≤ d) :
    gammaDensity k u - gammaDensity k v ≤ exp 2 * gammaDensity k A * (2*d) := by
  have hh := logDensity_lipschitz hA hk hu hv
  rw [gamma_exp (show 0 < u by linarith),gamma_exp (show 0 < v by linarith),
    gamma_exp (show 0 < A by linarith),← exp_add]
  exact exp_sub_le_exp_mul.trans
    ((mul_le_mul_of_nonneg_left (hh.trans (by linarith only [hd])) (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (logDensity_max hA hk hu))
        (mul_nonneg (by norm_num) ((abs_nonneg _).trans hd))))


private theorem tail_sub_integral {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    gammaTail k x - gammaTail k y = ∫ t in x..y, gammaDensity k t := by
  have h1 : gammaTail k 0 - gammaTail k x = ∫ t in (0:ℝ)..x, gammaDensity k t :=
    intervalIntegral.integral_Ioi_sub_Ioi (gammaDensity_integrable k) hx
  have h2 : gammaTail k 0 - gammaTail k y = ∫ t in (0:ℝ)..y, gammaDensity k t :=
    intervalIntegral.integral_Ioi_sub_Ioi (gammaDensity_integrable k) hy
  have hc := gammaDensity_continuous k
  rw [← intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 y)
    (hc.intervalIntegrable 0 x),← h2,← h1]
  ring

private theorem tail_error {k : ℕ} {A x y s d : ℝ}
    (hA : 2 ≤ A) (hk : (k:ℝ) ≤ 2*A+1) (hs : A ≤ s)
    (hd : d ≤ 1) (hx : |x-s| ≤ d) (hy : |y-s| ≤ d) :
    |gammaTail k x - gammaTail k y - (y-x) * gammaDensity k s| ≤
      exp 2 * gammaDensity k A * (2*d) * (2*d) := by
  have hm {u : ℝ} (h : |u-s| ≤ d) : u ∈ Icc (s-d) (s+d) :=
    ⟨by linarith only [(abs_sub_le_iff.mp h).2],
      by linarith only [(abs_sub_le_iff.mp h).1]⟩
  have hx' : 0 ≤ x := by linarith only [hA,hs,hd,(hm hx).1]
  have hy' : 0 ≤ y := by linarith only [hA,hs,hd,(hm hy).1]
  have hh : |y-x| ≤ 2*d := (abs_sub_le y s x).trans (by
    rw [abs_sub_comm s x]; linarith only [hx,hy])
  have hbound (t : ℝ) (ht : t ∈ uIoc x y) :
      ‖gammaDensity k t - gammaDensity k s‖ ≤ exp 2 * gammaDensity k A * (2*d) := by
    have h := uIcc_subset_Icc (hm hx) (hm hy) (uIoc_subset_uIcc ht)
    have ht' : A-1 ≤ t := by linarith only [hs,hd,h.1]
    have hs' : A-1 ≤ s := by linarith only [hs]
    have hts : |t-s| ≤ d :=
      abs_sub_le_iff.mpr ⟨by linarith only [h.2],by linarith only [h.1]⟩
    rw [Real.norm_eq_abs]
    exact abs_sub_le_iff.mpr ⟨density_upper_error hA hk ht' hs' hts,
      density_upper_error hA hk hs' ht' ((abs_sub_comm s t).trans_le hts)⟩
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [intervalIntegral.integral_sub ((gammaDensity_continuous k).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,
    ← tail_sub_integral hx' hy'] at hi
  have ha : 0 < A := by linarith only [hA]
  have hdp := (abs_nonneg _).trans hx
  exact hi.trans (mul_le_mul_of_nonneg_left hh (by rw [gamma_exp ha]; positivity))


private theorem endpoint_error {M R r t η : ℝ} (hr : 0 < r) (hrM : r ≤ M)
    (hη : η ≤ 1) (ht : |t| ≤ η) :
    |R^2*(r+t)^2 - R^2*r^2| ≤ (2*M+1)*(R^2*η) := by
  have he : |r+t+r| ≤ 2*M+1 := by
    have hh := (abs_add_le (r+t) r).trans (add_le_add_left (abs_add_le r t) _)
    rw [abs_of_pos hr] at hh
    linarith only [hh,ht,hη,hrM]
  rw [← mul_sub,sq_sub_sq,add_sub_cancel_left,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg R)]
  calc
    _ ≤ R^2*((2*M+1)*η) :=
      mul_le_mul_of_nonneg_left (mul_le_mul he ht (abs_nonneg _) ((abs_nonneg _).trans he))
        (sq_nonneg _)
    _ = _ := by ring

/-- Uniform signed linearization, including both signs of q and the
integer rounding error in the admissible mode. -/
theorem gamma_difference_estimate {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ {R η r q : ℝ} {k : ℕ},
      0 < R → 0 ≤ η → m ≤ r → r ≤ M → |q| ≤ 1 → 2 ≤ R^2*m^2 →
      (k:ℝ) ≤ 2*(R^2*m^2)+1 → R^2*η ≤ δ →
      |gammaTail k (R^2*(r-η*q)^2) - gammaTail k (R^2*(r+η*q)^2) -
        4*(R^2*η)*r*q*gammaDensity k (R^2*r^2)| ≤
        C*(R^2*η)^2*gammaDensity k (R^2*m^2) := by
  refine ⟨4 * exp 2 * (2*M+1)^2,min (2/m^2) (1/(2*M+1)),by positivity,by positivity,?_⟩
  intro R η r q k hR hη hmr hrM hq hA hk hδ
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hmr 2) (sq_nonneg R)
  have hd : (2*M+1)*(R^2*η) ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2*M+1)).mp (hδ.trans (min_le_right _ _))
  have hsmall : η ≤ 1 := by
    have h := (le_div_iff₀ (sq_pos_of_pos hm)).mp (hδ.trans (min_le_left _ _))
    linarith only [mul_le_mul_of_nonneg_right hA hη,h]
  have ht : |η*q| ≤ η := by
    rw [abs_mul,abs_of_nonneg hη]
    exact mul_le_of_le_one_right hη hq
  have hu := endpoint_error (hm.trans_le hmr) hrM hsmall (R:=R) (t:=-(η*q))
    ((abs_neg _).trans_le ht)
  rw [← sub_eq_add_neg] at hu
  have hv := endpoint_error (hm.trans_le hmr) hrM hsmall (R:=R) ht
  have h := tail_error hA hk hs hd hu hv
  rw [show R^2*(r+η*q)^2 - R^2*(r-η*q)^2 = 4*(R^2*η)*r*q by ring] at h
  exact h.trans_eq (by ring)

#print axioms gamma_difference_estimate
end Wigner.Oval.StripProfile
