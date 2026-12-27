module
public import WignerEndpointProperRegionDot
public import WignerDecay

@[expose] public section

/-! A quantitative regional Wigner bound through finitely many L²
position/derivative seminorms. This is the finite-window alternative to
invoking an external convex-symbol boundedness theorem: any fixed
region obeys the stated Schwartz bound. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Wigner.Fock
open scoped ComplexConjugate SchwartzMap
set_option maxHeartbeats 1600000

/-- All five L² norms for each of multiplication by x and differentiation.
No dependence on the region or modulation parameters. -/
def endpointWaveSizeDot (u : 𝓢(ℝ,ℂ)) : ℝ :=
  ∑ j ∈ Finset.range 5,
    (‖((timesPosition^[j]) u).toLp 2 (volume : Measure ℝ)‖+
     ‖((waveDerivative^[j]) u).toLp 2 (volume : Measure ℝ)‖)

theorem endpointWaveSize_nonneg_dot (u : 𝓢(ℝ,ℂ)) :
    0≤endpointWaveSizeDot u := by
  unfold endpointWaveSizeDot
  positivity

theorem endpointWaveSize_position_dot (u : 𝓢(ℝ,ℂ)) {j : ℕ} (hj : j≤4) :
    ‖((timesPosition^[j]) u).toLp 2 (volume : Measure ℝ)‖≤endpointWaveSizeDot u := by
  unfold endpointWaveSizeDot
  calc
    _ ≤ ‖((timesPosition^[j]) u).toLp 2 (volume : Measure ℝ)‖ +
        ‖((waveDerivative^[j]) u).toLp 2 (volume : Measure ℝ)‖ :=
      le_add_of_nonneg_right (norm_nonneg _)
    _ ≤ _ := Finset.single_le_sum (f := fun i : ℕ =>
        ‖((timesPosition^[i]) u).toLp 2 (volume : Measure ℝ)‖ +
        ‖((waveDerivative^[i]) u).toLp 2 (volume : Measure ℝ)‖)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (show j < 5 by omega))

theorem endpointWaveSize_derivative_dot (u : 𝓢(ℝ,ℂ)) {j : ℕ} (hj : j≤4) :
    ‖((waveDerivative^[j]) u).toLp 2 (volume : Measure ℝ)‖≤endpointWaveSizeDot u := by
  unfold endpointWaveSizeDot
  calc
    _ ≤ ‖((timesPosition^[j]) u).toLp 2 (volume : Measure ℝ)‖ +
        ‖((waveDerivative^[j]) u).toLp 2 (volume : Measure ℝ)‖ :=
      le_add_of_nonneg_left (norm_nonneg _)
    _ ≤ _ := Finset.single_le_sum (f := fun i : ℕ =>
        ‖((timesPosition^[i]) u).toLp 2 (volume : Measure ℝ)‖ +
        ‖((waveDerivative^[i]) u).toLp 2 (volume : Measure ℝ)‖)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (show j < 5 by omega))

theorem endpointWignerPower_bound_dot
    (D : 𝓢(ℝ,ℂ) → 𝓢(ℝ,ℂ)) (w : ℝ → ℝ → ℝ)
    (hstep : ∀ (u v : 𝓢(ℝ,ℂ)) (q p : ℝ),
      |w q p| * ‖wigner 1 u v q p‖ ≤
        (‖wigner 1 (D u) v q p‖+‖wigner 1 u (D v) q p‖)/2)
    (m : ℕ) (u v : 𝓢(ℝ,ℂ)) (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hu : ∀ j≤m, ‖((D^[j]) u).toLp 2 (volume : Measure ℝ)‖≤A)
    (hv : ∀ j≤m, ‖((D^[j]) v).toLp 2 (volume : Measure ℝ)‖≤B)
    (q p : ℝ) : |w q p|^m*‖wigner 1 u v q p‖≤π⁻¹*A*B := by
  induction m generalizing u v with
  | zero =>
    have h := wignerLp_bound (h:=1) one_pos (u.toLp 2) (v.toLp 2) (coordinate q p)
    rw [wignerLp_schwartz] at h
    simp only [pow_zero,one_mul]
    refine (by simpa [coordinate] using h : ‖wigner 1 u v q p‖≤
      π⁻¹*‖u.toLp 2 (volume : Measure ℝ)‖*‖v.toLp 2 (volume : Measure ℝ)‖).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hu 0 (by omega)) (by positivity))
      (hv 0 (by omega)) (norm_nonneg _) (by positivity)
  | succ m ih =>
    have hab := ih (D u) v
      (fun j hj => by rw [← Function.iterate_succ_apply]; exact hu (j+1) (by omega))
      (fun j hj => hv j (by omega))
    have hba := ih u (D v) (fun j hj => hu j (by omega))
      (fun j hj => by rw [← Function.iterate_succ_apply]; exact hv (j+1) (by omega))
    rw [pow_succ,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hstep u v q p) (by positivity)).trans ?_
    rw [← mul_div_assoc,mul_add]
    linarith only [hab,hba]

private theorem endpointPositionStep_dot (u v : 𝓢(ℝ,ℂ)) (q p : ℝ) :
    |q| * ‖wigner 1 u v q p‖≤
      (‖wigner 1 (timesPosition u) v q p‖+‖wigner 1 u (timesPosition v) q p‖)/2 := by
  have h := norm_add_le (wigner 1 (timesPosition u) v q p) (wigner 1 u (timesPosition v) q p)
  rw [wigner_position one_pos,norm_mul,norm_mul,Complex.norm_two,Complex.norm_real,
    Real.norm_eq_abs] at h
  linarith

private theorem endpointMomentumStep_dot (u v : 𝓢(ℝ,ℂ)) (q p : ℝ) :
    |p| * ‖wigner 1 u v q p‖≤
      (‖wigner 1 (waveDerivative u) v q p‖+‖wigner 1 u (waveDerivative v) q p‖)/2 := by
  have h := norm_sub_le (wigner 1 (waveDerivative u) v q p) (wigner 1 u (waveDerivative v) q p)
  rw [wigner_momentum one_pos,norm_mul,norm_mul,norm_mul,norm_mul,
    Complex.norm_two,Complex.norm_of_nonneg pi_pos.le,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (show 0<π*1 by positivity)] at h
  apply le_trans _ (div_le_div_of_nonneg_right h (by norm_num : 0 ≤ (2:ℝ)))
  apply le_of_eq
  have := pi_pos
  field_simp

theorem endpointWigner_decay_bound_dot (u v : 𝓢(ℝ,ℂ)) (q p : ℝ) :
    ‖wigner 1 u v q p‖≤
      9*(π⁻¹*endpointWaveSizeDot u*endpointWaveSizeDot v)*
        ((1+q^2)⁻¹*(1+p^2)⁻¹) := by
  let A := endpointWaveSizeDot u
  let B := endpointWaveSizeDot v
  let C := π⁻¹*A*B
  have hp j (hj : j≤4) := endpointWignerPower_bound_dot timesPosition
    (fun q _ => q) endpointPositionStep_dot j u v A B
    (endpointWaveSize_nonneg_dot u) (endpointWaveSize_nonneg_dot v)
    (fun t ht => endpointWaveSize_position_dot u (ht.trans hj))
    (fun t ht => endpointWaveSize_position_dot v (ht.trans hj)) q p
  have hm := endpointWignerPower_bound_dot waveDerivative
    (fun _ p => p) endpointMomentumStep_dot 4 u v A B
    (endpointWaveSize_nonneg_dot u) (endpointWaveSize_nonneg_dot v)
    (fun t ht => endpointWaveSize_derivative_dot u ht)
    (fun t ht => endpointWaveSize_derivative_dot v ht) q p
  have h0 : ‖wigner 1 u v q p‖≤C := by simpa [C] using hp 0 (by omega)
  have h4 : |q|^4*‖wigner 1 u v q p‖≤C := hp 4 (by omega)
  have hm4 : |p|^4*‖wigner 1 u v q p‖≤C := hm
  have hw : (1+q^2)*(1+p^2)≤3*(1+|q|^4+|p|^4) := by
    rw [show (4:ℕ) = 2*2 by norm_num, pow_mul (|_|), pow_mul (|_|), sq_abs, sq_abs]
    nlinarith only [sq_nonneg (1-q^2),sq_nonneg (1-p^2),sq_nonneg (q^2-p^2)]
  have hcalc : ((1+q^2)*(1+p^2))*‖wigner 1 u v q p‖≤9*C := by
    calc
      _ ≤ 3*(1+|q|^4+|p|^4)*‖wigner 1 u v q p‖ :=
        mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ = 3*(‖wigner 1 u v q p‖+|q|^4*‖wigner 1 u v q p‖+
          |p|^4*‖wigner 1 u v q p‖) := by ring
      _ ≤ _ := by linarith only [h0,h4,hm4]
  rw [← mul_inv,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  simpa [C,A,B,mul_comm] using hcalc

def endpointRegionalBoundConstantDot : ℝ :=
  9*π⁻¹*(∫ x : ℝ,(1+x^2)⁻¹)^2

theorem endpointRegionalBoundConstant_nonneg_dot : 0≤endpointRegionalBoundConstantDot := by
  unfold endpointRegionalBoundConstantDot
  positivity

theorem endpointRegionForm_bound_dot (S : Set ℂ) (u v : 𝓢(ℝ,ℂ)) :
    ‖endpointRegionFormDot S u v‖≤
      endpointRegionalBoundConstantDot*endpointWaveSizeDot u*endpointWaveSizeDot v := by
  let C := 9*(π⁻¹*endpointWaveSizeDot u*endpointWaveSizeDot v)
  let g := fun z : ℂ => C*((1+z.re^2)⁻¹*(1+z.im^2)⁻¹)
  have hi := (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul C
  rw [← Measure.volume_eq_prod] at hi
  have hg : Integrable g :=
    Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable hi
  have hu := endpointWaveSize_nonneg_dot u
  have hv := endpointWaveSize_nonneg_dot v
  have hn : ∀ᵐ z,0≤g z := ae_of_all _ fun _ => by
    unfold g C
    positivity
  have hb : ‖∫ z in S,wignerLp 1 (u.toLp 2) (v.toLp 2) z‖≤ ∫ z in S,g z := by
    apply norm_integral_le_of_norm_le hg.integrableOn
    exact ae_of_all _ fun z => by
      simp only [wignerLp_schwartz]
      exact endpointWigner_decay_bound_dot u v z.re z.im
  change ‖∫ z in S,wignerLp 1 (u.toLp 2) (v.toLp 2) z‖≤_
  refine hb.trans ((setIntegral_le_integral hg hn).trans_eq ?_)
  have mp := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  rw [← mp.integral_comp' g,Measure.volume_eq_prod]
  simp only [g,Function.comp_apply,Complex.measurableEquivRealProd_symm_apply]
  rw [integral_const_mul,integral_prod _
    (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq)]
  simp only [integral_const_mul, integral_mul_const]
  unfold C endpointRegionalBoundConstantDot
  ring

#print axioms endpointWaveSize_position_dot
#print axioms endpointWaveSize_derivative_dot
#print axioms endpointWignerPower_bound_dot
#print axioms endpointWigner_decay_bound_dot
#print axioms endpointRegionForm_bound_dot
end Wigner.NegativeCorrection
