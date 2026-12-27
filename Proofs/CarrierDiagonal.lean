module
public import CarrierPairingDef

@[expose] public section

/-!
Gaussian estimates on the open subgraph, Lemma 3.4. The majorant permits
an arbitrary phase. For the decaying estimate we retain a quarter of the
Gaussian energy for integration and use the remainder to control the tail.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open MeasureTheory Real Set Filter

private theorem shifted_mass {u : ℝ} (hu : 0 < u) (x : ℝ) :
    (∫ t : ℝ, exp (-(u^2)*(t-x)^2)) = √π/u := by
  rw [integral_sub_right_eq_self (fun t : ℝ => exp (-(u^2)*t^2)) x,
    integral_gaussian,sqrt_div pi_pos.le,sqrt_sq hu.le]

/-- A Gaussian majorant for the integral, with arbitrary gain D in the exponent
and both reciprocal widths rescaled by s. -/
theorem subgraph_gaussian_majorant {f : ℝ → ℝ} {F : ℝ → ℝ → ℂ}
    {σ x l s D : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (hF : ∀ q p : ℝ, p < f q → ‖F q p‖ ≤ π⁻¹ *
      exp (-((q-x)^2/σ^2) - σ^2*(p-l)^2))
    (hD : ∀ q p : ℝ, p < f q → D ≤ (1 - s^2)*((q-x)^2/σ^2 + σ^2*(p-l)^2)) :
    ‖∫ q : ℝ, ∫ p in Iio (f q), F q p‖ ≤ exp (-D)/s^2 := by
  have hu := div_pos hs hσ
  have hv := mul_pos hs hσ
  have hp := sqrt_pos.mpr pi_pos
  let K := π⁻¹ * exp (-D)
  have hk : 0 < K := by unfold K; positivity
  have hq := ((integrable_exp_neg_mul_sq (pow_pos hu 2)).comp_sub_right x).const_mul
    (K * (√π/(s*σ)))
  refine (norm_integral_le_of_norm_le hq ?_).trans_eq ?_
  · filter_upwards with q
    let C := K * exp (-((s/σ)^2)*(q-x)^2)
    have hc : 0 < C := by unfold C; positivity
    have hi := ((integrable_exp_neg_mul_sq (pow_pos hv 2)).comp_sub_right l).const_mul C
    change ‖∫ p in Iio (f q), F q p‖ ≤ K * (√π/(s*σ)) * exp (-((s/σ)^2)*(q-x)^2)
    calc
      _ ≤ ∫ p in Iio (f q), C * exp (-((s*σ)^2)*(p-l)^2) := by
        apply norm_integral_le_of_norm_le hi.integrableOn
        filter_upwards [ae_restrict_mem measurableSet_Iio] with p h
        apply (hF q p h).trans
        unfold C K
        rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pi_pos.le)
        rw [exp_le_exp,div_pow,mul_pow]
        have he := hD q p h
        simp only [div_eq_mul_inv] at he ⊢
        linarith only [he]
      _ ≤ ∫ p : ℝ, C * exp (-((s*σ)^2)*(p-l)^2) :=
        setIntegral_le_integral hi (ae_of_all _ fun _ => mul_nonneg hc.le (exp_pos _).le)
      _ = _ := by rw [integral_const_mul,shifted_mass hv]; unfold C; ring
  · change (∫ q : ℝ, K * (√π/(s*σ)) * exp (-((s/σ)^2)*(q-x)^2)) = _
    rw [integral_const_mul,shifted_mass hu]
    unfold K
    have hpi := pi_pos
    field_simp
    rw [sq_sqrt pi_pos.le]

/-- A phase factor of modulus at most one does not affect the mass bound. -/
theorem subgraph_gaussian_le_one {f : ℝ → ℝ} {F : ℝ → ℝ → ℂ}
    {σ x l : ℝ} (hσ : 0 < σ)
    (hF : ∀ q p : ℝ, p < f q → ‖F q p‖ ≤ π⁻¹ *
      exp (-((q-x)^2/σ^2) - σ^2*(p-l)^2)) :
    ‖∫ q : ℝ, ∫ p in Iio (f q), F q p‖ ≤ 1 := by
  simpa using subgraph_gaussian_majorant (D:=0) hσ zero_lt_one hF (by simp)

/-- A position center in the inner interval and a momentum center at least
δM above M/8 force a Gaussian tail on the entire subgraph. -/
theorem subgraph_gaussian_tail {f : ℝ → ℝ} {F : ℝ → ℝ → ℂ}
    {a M x l σ δ : ℝ} (ha : 0 < a) (hM : 0 < M)
    (hσ : 0 < σ) (hs : σ^2 = a/M)
    (hx : |x| ≤ 2*a) (hδ : δ ∈ Icc (0:ℝ) 1) (hl : M/8 + δ*M ≤ l)
    (hf : ∀ q : ℝ, |q| ≤ 3*a → |f q| ≤ M/8)
    (hF : ∀ q p : ℝ, p < f q → ‖F q p‖ ≤ π⁻¹ *
      exp (-((q-x)^2/σ^2) - σ^2*(p-l)^2)) :
    ‖∫ q : ℝ, ∫ p in Iio (f q), F q p‖ ≤ 4 * exp (-(δ^2/2)*a*M) := by
  have he (q p : ℝ) (h : p < f q) :
      δ^2*a*M ≤ (q-x)^2/σ^2 + σ^2*(p-l)^2 := by
    by_cases hq : |q| ≤ 3*a
    · have hd : δ*M ≤ l-p := by linarith only [hl,h,(le_abs_self _).trans (hf q hq)]
      have hh := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hδ.1 hM.le) hd 2) (sq_nonneg σ)
      rw [← neg_sub p l,neg_sq] at hh
      apply le_add_of_nonneg_of_le (by positivity)
      refine le_trans (le_of_eq ?_) hh
      rw [hs]
      field_simp
    · have hd : a ≤ |q-x| := by
        have hb : |q| ≤ |q-x| + |x| := by simpa using abs_add_le (q-x) x
        linarith only [hx,hq,hb]
      have hh := pow_le_pow_left₀ ha.le hd 2
      rw [sq_abs] at hh
      have hd' := pow_le_pow_left₀ hδ.1 hδ.2 2
      rw [one_pow] at hd'
      apply le_add_of_le_of_nonneg _ (by positivity)
      calc
        _ ≤ 1*a*M := by gcongr
        _ = a^2/σ^2 := by rw [hs]; field_simp
        _ ≤ _ := by gcongr
  have hd (q p : ℝ) (h : p < f q) :
      δ^2/2*a*M ≤ (1-(1/2:ℝ)^2)*((q-x)^2/σ^2 + σ^2*(p-l)^2) := by
    linarith only [he q p h, show 0 ≤ δ^2*a*M by positivity]
  refine (subgraph_gaussian_majorant hσ (by norm_num) hF hd).trans_eq ?_
  rw [neg_mul,neg_mul]
  ring


private theorem pairingG_density (σ k x l q p : ℝ) :
    ‖(π:ℂ)⁻¹ * (exp (-((q-x)^2/σ^2) - σ^2*(p-l)^2) : ℂ) *
      Complex.exp (2 * Complex.I * k * ((q-x:ℝ):ℂ))‖ ≤
      π⁻¹ * exp (-((q-x)^2/σ^2) - σ^2*(p-l)^2) := by
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg pi_pos.le,Real.norm_of_nonneg (exp_pos _).le,Complex.norm_exp]
  simp [Complex.mul_re]

theorem pairingG_diagonal_le_one (f : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) (x l : ℝ) :
    ‖pairingG f σ 0 x l‖ ≤ 1 := by
  unfold pairingG
  exact subgraph_gaussian_le_one hσ (fun q p _ => pairingG_density σ 0 x l q p)

theorem pairingG_diagonal_tail {f : ℝ → ℝ} {a M x l : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hx : |x| ≤ 2*a) (hl : M/2 ≤ l)
    (hf : ∀ q : ℝ, |q| ≤ 3*a → |f q| ≤ M/8) :
    ‖pairingG f (√(a/M)) 0 x l‖ ≤ 4 * exp (-(1/32)*a*M) := by
  have hs := div_pos ha hM
  unfold pairingG
  convert subgraph_gaussian_tail (δ:=1/4) ha hM (sqrt_pos.mpr hs) (sq_sqrt hs.le)
    hx (by norm_num) (show M/8 + (1/4)*M ≤ l by linarith) hf
    (fun q p _ => pairingG_density (√(a/M)) 0 x l q p) using 1
  norm_num

/-- Continuity suffices to choose a threshold depending on the scale a.
The constants in the diagonal estimates are independent of a and f. -/
theorem pairingG_diagonal_decay {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ x l : ℝ, |x| ≤ 2*a → |l| ≤ M/2 →
      ‖pairingG f (√(a/M)) 0 x (l+M)‖ ≤ 4 * exp (-(1/32)*a*M) ∧
      ‖pairingG f (√(a/M)) 0 x (l-M)‖ ≤ 1 := by
  filter_upwards [eventually_gt_atTop 0] with a ha
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=-(3*a)) (b:=3*a)).bddAbove_image hf.abs.continuousOn
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (8*K)] with M hM hk
  intro x l hx hl
  refine ⟨pairingG_diagonal_tail ha hM hx (by linarith only [(abs_le.mp hl).1]) ?_,
    pairingG_diagonal_le_one f (sqrt_pos.mpr (div_pos ha hM)) _ _⟩
  intro q hq
  have hh : |f q| ≤ K := hK ⟨q,abs_le.mp hq,rfl⟩
  linarith only [hh,hk]

#print axioms subgraph_gaussian_majorant
#print axioms subgraph_gaussian_le_one
#print axioms subgraph_gaussian_tail
#print axioms pairingG_diagonal_le_one
#print axioms pairingG_diagonal_tail
#print axioms pairingG_diagonal_decay

end Wigner.NegativeCorrection
