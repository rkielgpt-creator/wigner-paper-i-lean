module
public import WignerEndpointRegionalBoundDot
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-! Explicit compact-cutoff control for the finite modulation window.
The estimates use only bounded coefficient derivatives, the actual
Gaussian packet and finite Schwartz seminorms. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped SchwartzMap
set_option maxHeartbeats 1200000

theorem endpointPosition_iterate_dot (u : 𝓢(ℝ,ℂ)) (j : ℕ) (t : ℝ) :
    ((timesPosition^[j]) u) t=(t:ℂ)^j*u t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',timesPosition_apply,ih,pow_succ]
    ring

theorem endpointDerivative_iterate_dot (u : 𝓢(ℝ,ℂ)) (j : ℕ) (t : ℝ) :
    ((waveDerivative^[j]) u) t=iteratedDeriv j u t := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',waveDerivative_eq,funext ih,iteratedDeriv_succ]

theorem endpointWaveSize_from_pointwise_dot :
    ∃ k : ℕ,∃ C : ℝ,0≤C ∧
      ∀ (u : 𝓢(ℝ,ℂ)) (B : ℝ),0≤B →
        (∀ i≤k+4,∀ j≤4,∀ t : ℝ, |t|^i*‖iteratedDeriv j u t‖≤B) →
        endpointWaveSizeDot u≤C*B := by
  obtain ⟨k,C,hC,hLp⟩ := SchwartzMap.norm_toLp_le_seminorm ℂ ℂ 2
    (volume : Measure ℝ)
  refine ⟨k,10*C,by positivity,?_⟩
  intro u B hB hu
  have hpos (j : ℕ) (hj : j≤4) :
      ‖((timesPosition^[j]) u).toLp 2 (volume : Measure ℝ)‖≤C*B := by
    refine (hLp _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    apply Seminorm.finset_sup_apply_le hB
    intro i hi
    have hii : i≤(k,0) := Finset.mem_Iic.mp hi
    have h1 : i.1≤k := hii.1
    have h2 : i.2=0 := Nat.eq_zero_of_le_zero hii.2
    change SchwartzMap.seminorm ℂ i.1 i.2 ((timesPosition^[j]) u)≤B
    rw [h2]
    apply SchwartzMap.seminorm_le_bound' ℂ _ _ _ hB
    intro t
    rw [iteratedDeriv_zero,endpointPosition_iterate_dot,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,← mul_assoc,← pow_add]
    simpa using hu (i.1+j) (by omega) 0 (by omega) t
  have hder (j : ℕ) (hj : j≤4) :
      ‖((waveDerivative^[j]) u).toLp 2 (volume : Measure ℝ)‖≤C*B := by
    refine (hLp _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    apply Seminorm.finset_sup_apply_le hB
    intro i hi
    have hii : i≤(k,0) := Finset.mem_Iic.mp hi
    have h1 : i.1≤k := hii.1
    have h2 : i.2=0 := Nat.eq_zero_of_le_zero hii.2
    change SchwartzMap.seminorm ℂ i.1 i.2 ((waveDerivative^[j]) u)≤B
    rw [h2]
    apply SchwartzMap.seminorm_le_bound' ℂ _ _ _ hB
    intro t
    rw [iteratedDeriv_zero,endpointDerivative_iterate_dot]
    exact hu i.1 (by omega) j hj t
  unfold endpointWaveSizeDot
  calc
    _ ≤ ∑ _j ∈ Finset.range 5,(C*B+C*B) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := Finset.mem_range.mp hj
      exact add_le_add (hpos j (by omega)) (hder j (by omega))
    _ = _ := by norm_num; ring

def endpointCutPacketDot (χ u : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (⇑χ) u

theorem endpointCutPacket_apply_dot (χ u : 𝓢(ℝ,ℂ)) (t : ℝ) :
    endpointCutPacketDot χ u t=χ t*u t := by
  exact SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth u t

theorem endpointCutPacket_supported_dot {I S : Set ℝ}
    (hS : IsCompact S) (hSI : S⊆I) (χ u : 𝓢(ℝ,ℂ))
    (hχ : ∀ t∉S,χ t=0) :
    endpointCutPacketDot χ u∈endpointSupportedSchwartzDot I := by
  exact ⟨S,hS,hSI,fun t ht=>by rw [endpointCutPacket_apply_dot,hχ t ht,zero_mul]⟩

/-- Every fixed smooth compact-support multiplier has a uniform maximum
over the first five derivatives. The subtraction of 1 is included. -/
theorem endpointCutMultiplier_bound_dot (χ : 𝓢(ℝ,ℂ)) :
    ∃ A : ℝ,1≤A ∧ ∀ j≤4,∀ t : ℝ,‖iteratedDeriv j (fun t=>χ t-1) t‖≤A := by
  let A := 1+∑ j ∈ Finset.range 5,SchwartzMap.seminorm ℂ 0 j χ
  have hA : 1≤A := le_add_of_nonneg_right (by positivity)
  refine ⟨A,hA,?_⟩
  intro j hj t
  have h := SchwartzMap.le_seminorm' ℂ 0 j χ t
  simp only [pow_zero,one_mul] at h
  have hsum : SchwartzMap.seminorm ℂ 0 j χ≤
      ∑ j ∈ Finset.range 5,SchwartzMap.seminorm ℂ 0 j χ :=
    Finset.single_le_sum (f:=fun i : ℕ => SchwartzMap.seminorm ℂ 0 i χ)
      (fun _ _=>by positivity) (Finset.mem_range.mpr (show j<5 by omega))
  by_cases hj0 : j=0
  · rw [hj0,iteratedDeriv_zero]
    have h' : ‖χ t‖≤SchwartzMap.seminorm ℂ 0 0 χ := by simpa [hj0] using h
    exact (norm_sub_le _ _).trans (by
      rw [norm_one]
      unfold A
      linarith [show SchwartzMap.seminorm ℂ 0 0 χ≤
        ∑ j ∈ Finset.range 5,SchwartzMap.seminorm ℂ 0 j χ by simpa [hj0] using hsum])
  · have he : iteratedDeriv j (fun t=>χ t-1) t=iteratedDeriv j χ t := by
      rw [iteratedDeriv_fun_sub (χ.smooth j).contDiffAt contDiffAt_const,
        iteratedDeriv_const,if_neg hj0,sub_zero]
    rw [he]
    exact h.trans (hsum.trans (by unfold A; linarith))

/-- Leibniz plus vanishing in the cutoff neighborhood. This theorem does
not assume bounds on derivatives of the cutoff error itself. -/
theorem endpointCutPacket_derivative_bound_dot (χ u : 𝓢(ℝ,ℂ))
    {A K M r x : ℝ} (hA : 1≤A) (hK : 0≤K) (hM : 1≤M)
    (hr : 0<r)
    (hχ : ∀ t,|t-x|<r → χ t=1)
    (hχder : ∀ j≤4,∀ t : ℝ,‖iteratedDeriv j (fun t=>χ t-1) t‖≤A)
    (hu : ∀ j≤4,∀ t : ℝ,‖iteratedDeriv j u t‖≤
      K*M^5*(1+|t-x|)^4*exp (-M*(t-x)^2/2)) :
    ∀ j≤4,∀ t : ℝ,
      ‖iteratedDeriv j (⇑(endpointCutPacketDot χ u-u)) t‖≤
        16*A*K*M^5*(1+|t-x|)^4*
          exp (-r^2*M/4)*exp (-(t-x)^2/4) := by
  intro j hj t
  have hA0 : 0 ≤ A := by linarith
  have hM0 : 0 ≤ M := by linarith
  have he : ⇑(endpointCutPacketDot χ u-u) =
      fun t => (χ t-1)*u t := by
    funext t
    change endpointCutPacketDot χ u t - u t = _
    rw [endpointCutPacket_apply_dot]
    ring
  rw [he]
  by_cases ht : |t-x|<r
  · have hsmall : ∀ᶠ y in 𝓝 t,|y-x|<r :=
      (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds ht
    have hz : (fun y => (χ y-1)*u y)=ᶠ[𝓝 t] (fun _=>0) := by
      filter_upwards [hsmall] with y hy
      simp [hχ y hy]
    rw [hz.iteratedDeriv_eq j]
    simp [iteratedDeriv_const] <;> positivity
  · have hdiff : ContDiffAt ℝ j (fun t=>χ t-1) t :=
      ((χ.smooth j).sub contDiff_const).contDiffAt
    have hud : ContDiffAt ℝ j (⇑u) t := (u.smooth j).contDiffAt
    rw [iteratedDeriv_fun_mul hdiff hud]
    have hsum := norm_sum_le (Finset.range (j+1))
      (fun i : ℕ => (j.choose i:ℂ)*iteratedDeriv i (fun t=>χ t-1) t*
        iteratedDeriv (j-i) u t)
    refine hsum.trans ?_
    have hterm : ∀ i∈Finset.range (j+1),
        ‖(j.choose i:ℂ)*iteratedDeriv i (fun t=>χ t-1) t*
          iteratedDeriv (j-i) u t‖≤
        (j.choose i:ℝ)*(A*(K*M^5*(1+|t-x|)^4*exp (-M*(t-x)^2/2))) := by
      intro i hi
      have hii := Finset.mem_range.mp hi
      rw [norm_mul,norm_mul,Complex.norm_natCast,mul_assoc]
      gcongr
      · exact hχder i (by omega) t
      · exact hu (j-i) (by omega) t
    apply (Finset.sum_le_sum hterm).trans
    rw [← Finset.sum_mul]
    have hc : (∑ i ∈ Finset.range (j+1),(j.choose i:ℝ))=(2:ℝ)^j := by
      exact_mod_cast Nat.sum_range_choose j
    rw [hc]
    have h2 : (2:ℝ)^j≤16 := by interval_cases j <;> norm_num
    have hdist := pow_le_pow_left₀ hr.le (le_of_not_gt ht) 2
    rw [sq_abs] at hdist
    have hM' : 0≤M-1 := by linarith
    have hpay : -M*(t-x)^2/2≤-r^2*M/4-(t-x)^2/4 := by
      nlinarith [mul_le_mul_of_nonneg_right hdist (by positivity : 0≤M),
        mul_nonneg hM' (sq_nonneg (t-x))]
    calc
      _ ≤ 16*A*(K*M^5*(1+|t-x|)^4*exp (-M*(t-x)^2/2)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hA0) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc,← mul_assoc,← mul_assoc,
          mul_assoc (16*A*K*M^5*(1+|t-x|)^4),← exp_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply exp_le_exp.mpr
        linarith only [hpay]

#print axioms endpointWaveSize_from_pointwise_dot
#print axioms endpointCutPacket_apply_dot
#print axioms endpointCutPacket_supported_dot
#print axioms endpointCutMultiplier_bound_dot
#print axioms endpointCutPacket_derivative_bound_dot
end Wigner.NegativeCorrection
