module
public import FixedCountBandMeasure

@[expose] public section

/-! # Removing an inactive frequency

Integrate each omitted coordinate as a one-dimensional Dirichlet factor.
A fixed interval of unit width at frequency zero keeps the remaining
problem in the same Euclidean dimension.
-/

noncomputable section
namespace Flandrin.FixedCount.Difference
open Set MeasureTheory Oscillator Dirichlet

theorem wave_cost {ε U : ℝ} (hε : 0 < ε) (θ : ℝ) :
    ‖∫ t in symCut ε U, wave θ t‖ ≤ 16 := by
  by_cases he : ε ≤ U
  · rw [symCut,wave_truncation hε he,norm_mul,norm_mul,Complex.norm_two,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (abs_sub _ _) zero_le_two).trans
      (by linarith [uniform (U*θ),uniform (ε*θ),Real.pi_le_four])
  · have hi : symCut ε U = ∅ := Set.eq_empty_of_forall_notMem fun _ hx => he (hx.1.trans hx.2)
    simp [hi]

theorem dummy_cost : 1/2 ≤ ‖∫ t in Icc (1:ℝ) 2, wave 0 t‖ := by
  have h : wave 0 = fun x : ℝ => (↑(x⁻¹) : ℂ) := by
    funext x
    simp [wave]
  rw [h,integral_complex_ofReal (f := fun x : ℝ => x⁻¹),Complex.norm_real,Real.norm_eq_abs,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    integral_inv (by norm_num [uIcc]),div_one]
  refine le_trans ?_ (le_abs_self _)
  linarith only [Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)]

variable {m : ℕ} {ε U θ : Vec (m+1)}
  {S P A Z : Finset (Fin (m+1))} {j : Fin (m+1)} {f : Vec (m+1) → ℂ}

theorem integral_band_slice {g : Vec (m+1) → ℂ} (j : Fin (m+1))
    (hg : IntegrableOn g (band ε U S P)) :
    (∫ y in band ε U S P, g y) =
      ∫ w in Set.univ.pi (fun i => bandAxis ε U S P (j.succAbove i)),
        ∫ x in bandAxis ε U S P j, g (slice j x w) := by
  let e : ℝ × Vec m ≃ᵐ Vec (m+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm
  have hp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) j).symm _
  have hs : e ⁻¹' band ε U S P = bandAxis ε U S P j ×ˢ
      Set.univ.pi (fun i => bandAxis ε U S P (j.succAbove i)) := by
    ext p
    change slice j p.1 p.2 ∈ band ε U S P ↔ _
    simp only [band,Set.mem_univ_pi,j.forall_iff_succAbove,slice_self,slice_side,mem_prod]
  have hr := hp.restrict_preimage (s := band ε U S P) (band_compact ε U S P).measurableSet
  have hi := (hr.integrable_comp_emb e.measurableEmbedding).mpr hg
  rw [← hr.integral_comp' g,hs,Measure.volume_eq_prod,← Measure.prod_restrict]
  rw [hs,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  exact integral_prod_symm (g ∘ e) hi

theorem residual_slice (hj : j ∈ Z) (x : ℝ) (w : Vec m) :
    residual f A Z θ (slice j x w) = wave (θ j) x *
      (linearKernel (omitAt j θ) w * processed f A Z (slice j 0 w)) := by
  have h : mask Z (slice j x w) = mask Z (slice j 0 w) := by
    funext i
    revert i
    rw [j.forall_iff_succAbove]
    exact ⟨by simp [mask,hj],fun i => by simp [mask,slice_side]⟩
  rw [residual,linearKernel,j.prod_univ_succAbove,slice_self,mul_assoc,processed,h]
  simp only [slice_side,linearKernel,omitAt,processed]

theorem residual_factor (hε : ∀ i, 0 < ε i) (U : Vec (m+1))
    (hf : Continuous f) (S P A : Finset (Fin (m+1))) (hj : j ∈ Z) (θ : Vec (m+1)) :
    (∫ y in band ε U S P, residual f A Z θ y) =
      (∫ x in bandAxis ε U S P j, wave (θ j) x) *
      ∫ w in Set.univ.pi (fun i => bandAxis ε U S P (j.succAbove i)),
        linearKernel (omitAt j θ) w * processed f A Z (slice j 0 w) := by
  rw [integral_band_slice j (residual_band_integrable hε U hf S P A Z θ)]
  simp_rw [residual_slice hj,integral_mul_const,integral_const_mul]

#print axioms wave_cost
#print axioms dummy_cost
#print axioms residual_factor
end Flandrin.FixedCount.Difference
