module
public import AngularDecayMatrix
public import OvalVacuumCompression
public import RateShell
public import OvalFlatTransfer
public import StripProfilePhase
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
The determinant budget for a subcritical two-mode witness. Unlike the
vacuum test, the low index here grows with the square of the radius.
-/
noncomputable section
namespace Wigner.Fock.Rate
open Real Set Filter Metric MeasureTheory Wigner.Oval Wigner.Oval.StripProfile
open Wigner.Strip.Interior Wigner.Strip
open scoped ComplexConjugate NNReal
variable {p d R g : ℝ} {j m : ℕ}

private theorem common_tilt (hp : 0 < p) : tiltAction p p = tanh p := by
  have ht : decay.E p < 1 := (decay.decreases hp).trans_eq decay.at_zero
  have h := sub_pos.mpr ht
  have he := decay.pos p
  rw [← slope_eq]
  change (1-decay.E p)*(1-decay.E p)/(1-decay.E p*decay.E p) =
    (1-decay.E p)/(1+decay.E p)
  rw [show 1-decay.E p*decay.E p = (1-decay.E p)*(1+decay.E p) by ring]
  field_simp

private theorem diag_envelope (hp : 0 < p) (z : ℂ) (j : ℕ) :
    ‖cross 1 z j j‖ ≤ √(normalizer p p) * exp (-tanh p*‖z‖^2+2*p*j) := by
  have ht := cross_envelope hp hp ‖z‖ j j
  rw [common_tilt hp,show -tanh p*‖z‖^2+p*j+p*j = -tanh p*‖z‖^2+2*p*j by ring] at ht
  let a := Complex.exp (z.arg*Complex.I)
  have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz : a*(‖z‖:ℂ) = z := by rw [mul_comm];exact Complex.norm_mul_exp_arg_mul_I z
  have he := cross_rotation 1 (‖z‖:ℂ) ha j j
  rw [hz] at he
  rw [he,norm_mul,norm_mul,norm_pow,norm_pow,RCLike.norm_conj,ha,one_pow,one_mul,one_mul]
  exact ht

private theorem total_diag (j : ℕ) : (∫ z : ℂ, cross 1 z j j).re = 1 := by
  have h := hermiteLp_orthonormal (h:=1) zero_lt_one
  have hi : Integrable (wignerLp 1 (hermiteLp zero_lt_one j) (hermiteLp zero_lt_one j)) := by
    simp_rw [show wignerLp 1 (hermiteLp zero_lt_one j) (hermiteLp zero_lt_one j) =
      fun z => cross 1 z j j by funext z; rw [wignerLp_basis zero_lt_one]]
    exact cross_integrable zero_lt_one j j
  have hh := wignerLp_total zero_lt_one hi
  simp_rw [wignerLp_basis zero_lt_one] at hh
  rw [hh,inner_self_eq_norm_sq_to_K,h.norm_eq_one,RCLike.ofReal_one,one_pow,Complex.one_re]

theorem small_diag (hp : 0 < p) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : TestMask) (j : ℕ) (R g : ℝ), 0 ∈ P.K → 1 ≤ R →
      (∀ θ, |P.r θ - R| ≤ 1/R) → (g+d)*R^2 ≤ tanh p*R^2-2*p*j →
      1 - (∫ z in P.K, cross 1 z j j).re ≤ C * exp (-g*R^2) := by
  have ht : 0 < tanh p := (tiltAction_pos hp hp).trans_eq (common_tilt hp)
  let a := min d (tanh p)
  have ha : 0 < a := lt_min hd ht
  have han : a ≤ tanh p := min_le_right _ _
  have had : a ≤ d := min_le_left _ _
  let B := √(normalizer p p) * exp (2*tanh p)
  have hB : 0 < B := by unfold B; have := normalizer_pos hp hp; positivity
  refine ⟨B*(π/a),by positivity,?_⟩
  intro P j R g h0 hR hr hg
  have hR0 := zero_lt_one.trans_le hR
  have hf (z : ℂ) (hz : z ∈ P.Kᶜ) : R^2-2 ≤ ‖z‖^2 := by
    have hn : z ≠ 0 := by rintro rfl; exact hz h0
    have hlt : P.r z.arg < ‖z‖ := by
      by_contra! h'
      have hh := (P.radial.2 z.arg ‖z‖ (norm_pos_iff.mpr hn)).mpr h'
      rw [circleMap_zero_norm_arg] at hh
      exact hz hh
    have hlo := (le_div_iff₀ hR0).mp ((abs_sub_le_iff.mp (hr z.arg)).2)
    linarith only [hlo,mul_lt_mul_of_pos_right hlt hR0,sq_nonneg (R-‖z‖)]
  have hgauss : (∫ z : ℂ, exp (-a * ‖z‖^2)) = π/a := by
    simpa only [sub_zero] using translated_gaussian ha 0
  have hi : Integrable (fun z : ℂ => exp (-a * ‖z‖^2)) :=
    Integrable.of_integral_ne_zero (by rw [hgauss]; positivity)
  have hgap := congrArg Complex.re (integral_add_compl P.compact.measurableSet
    (cross_integrable zero_lt_one j j))
  rw [Complex.add_re,total_diag] at hgap
  rw [show 1 - (∫ z in P.K, cross 1 z j j).re = (∫ z in P.Kᶜ, cross 1 z j j).re by
    linarith only [hgap]]
  apply (Complex.re_le_norm _).trans
  have hmajor := hi.const_mul (B*exp (-g*R^2))
  calc
    _ ≤ ∫ z in P.Kᶜ, B*exp (-g*R^2)*exp (-a * ‖z‖^2) := by
      apply norm_integral_le_of_norm_le hmajor.integrableOn
      filter_upwards [ae_restrict_mem P.compact.measurableSet.compl] with z hz
      apply (diag_envelope hp z j).trans
      unfold B
      simp only [mul_assoc,← exp_add]
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      apply exp_le_exp.mpr
      linarith only [hg,mul_le_mul_of_nonneg_right had (sq_nonneg R),
        mul_le_mul_of_nonneg_left (hf z hz) (sub_nonneg.mpr han),ha]
    _ ≤ ∫ z : ℂ, B*exp (-g*R^2)*exp (-a * ‖z‖^2) :=
      setIntegral_le_integral hmajor (ae_of_all _ fun _ => by positivity)
    _ = _ := by rw [integral_const_mul,hgauss];ring

private theorem area_le_radius (Q : TestMask) {x : ℝ} (hx : 0 ≤ x) (hr : ∀ t, Q.r t ≤ x) :
    √(volume.real Q.K / (2*π)) ≤ x := by
  have hsub : Q.K ⊆ closedBall 0 x := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    by_cases hz0 : z = 0
    · simpa [hz0] using hx
    · have hc : circleMap 0 ‖z‖ z.arg ∈ Q.K := by rwa [circleMap_zero_norm_arg]
      exact ((Q.radial.2 z.arg ‖z‖ (norm_pos_iff.mpr hz0)).mp hc).trans (hr z.arg)
  have hv := measureReal_mono (μ := volume) hsub measure_closedBall_lt_top.ne
  rw [Measure.real,Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hx,ENNReal.coe_toReal,NNReal.coe_real_pi] at hv
  apply Real.sqrt_le_iff.mpr
  refine ⟨hx,(div_le_iff₀ (by positivity)).mpr ?_⟩
  change (volume Q.K).toReal ≤ _
  nlinarith only [hv,mul_nonneg pi_pos.le (sq_nonneg x)]

private theorem pair_compression {K : Set ℂ} {E : ℝ} (hk : IsCompact K)
    (hE : localizationExcess (h := 1) zero_lt_one hk ≤ E) (hk0 : m ≠ j) :
    ‖∫ z in K, cross 1 z j m‖^2 ≤
      (1 + E - (∫ z in K, cross 1 z j j).re) *
      (1 + E + √(volume.real K / (2*π))) := by
  have ho := hermiteLp_orthonormal (h := 1) zero_lt_one
  have hb := localization_orthogonal_compression hk hE
    (ho.norm_eq_one j) (ho.norm_eq_one m) (ho.inner_eq_zero hk0)
  have h0 := ((localizationExcess_le_iff zero_lt_one hk).mp hE).2 (hermiteLp zero_lt_one j)
  simp_rw [wignerLp_basis zero_lt_one] at hb h0
  rw [ho.norm_eq_one,one_pow,mul_one] at h0
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h0))
  have he := (Complex.abs_re_le_norm _).trans (cross_mask_bound hk m m)
  linarith only [(abs_le.mp he).1]


theorem mask_budget (hp : 0 < p) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : TestMask) (j m : ℕ) (R g : ℝ), j < m → 0 ∈ P.K →
      1 ≤ R → 0 < g → (∀ θ, |P.r θ - R| ≤ 1/R) →
      (g+d)*R^2 ≤ tanh p*R^2-2*p*j → P.error ≤ exp (-g*R^2) →
      ‖∫ z in P.K, cross 1 z j m‖^2 ≤ C * R * exp (-g*R^2) := by
  obtain ⟨C,hC,h⟩ := small_diag hp hd
  refine ⟨4*(C+1),by positivity,?_⟩
  intro P j m R g hj h0 hR hg hr hdiag he
  have hpos := zero_lt_one.trans_le hR
  have hx := area_le_radius P (show 0 ≤ 2*R by positivity) fun θ => by
    have hle := (abs_le.mp (hr θ)).2
    have hdv := (div_le_iff₀ hpos).mpr (show 1 ≤ 1*R by simpa using hR)
    linarith only [hle,hdv,hR]
  have he1 : exp (-g*R^2) ≤ 1 := exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) (sq_nonneg _))
  refine (pair_compression P.compact he hj.ne').trans ?_
  rw [show 4*(C+1)*R*exp (-g*R^2) = (C+1)*exp (-g*R^2)*(4*R) by ring]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · linarith only [h P j R g h0 hR hr hdiag]
  · linarith only [hx,he1,hR]

#print axioms small_diag
#print axioms mask_budget
end Wigner.Fock.Rate
