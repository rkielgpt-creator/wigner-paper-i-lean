module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

/-! Literal two square-norm expansions used before inverse-generator IBP
in Supplement Lemma 5.2, (5.3).  Translation is with respect to Lebesgue
measure.  No approximate discretization or spectral-band assertion.
The relative unitary is V_h(t)=U_t^* U_{t+h}; on the second application
it is W_{h,k}(t)=V_h(t)^* V_h(t+k). -/

open MeasureTheory Set Function
open scoped InnerProductSpace Interval ComplexConjugate

namespace Wigner.SupplementPV

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem integral_inner_left_dot (f : ℝ → H) (hf : Integrable f volume) (z : H) :
    (∫ x, ⟪f x,z⟫_ℂ) = ⟪(∫ x, f x),z⟫_ℂ := by
  calc
    _ = ∫ x, conj ⟪z,f x⟫_ℂ := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => (inner_conj_symm (f x) z).symm)
    _ = conj (∫ x, ⟪z,f x⟫_ℂ) := by
      exact integral_conj
    _ = _ := by rw [integral_inner hf z, inner_conj_symm]

/-- Exact compact-window cutoff for an ordinary continuous vector bump. -/
theorem norm_square_shift_expansion_dot (f : ℝ → H) (hf : Continuous f)
    (hsupp : ∀ x ∉ Icc (-2:ℝ) 2, f x = 0) :
    ((‖∫ x, f x‖ : ℂ)^2) =
      ∫ h in (-4:ℝ)..4, ∫ x, ⟪f x,f (x+h)⟫_ℂ := by
  have hcf : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Icc (-2:ℝ) 2)) (by
      intro x hx
      by_contra hn
      exact hx (hsupp x hn))
  have hfi : Integrable f volume := hf.integrable_of_hasCompactSupport hcf
  let K : ℝ×ℝ → ℂ := fun p => ⟪f p.1,f (p.1+p.2)⟫_ℂ
  have hk : Continuous K := by
    dsimp [K]
    exact (hf.comp continuous_fst).inner (hf.comp (continuous_fst.add continuous_snd))
  have hkcompact : HasCompactSupport K := HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc : IsCompact (Icc (-2:ℝ) 2)).prod
      (isCompact_Icc : IsCompact (Icc (-4:ℝ) 4))) (by
      intro p hp
      have hx : p.1 ∈ Icc (-2:ℝ) 2 := by
        by_contra hn
        exact hp (by simp [K,hsupp _ hn])
      have hy : p.1+p.2 ∈ Icc (-2:ℝ) 2 := by
        by_contra hn
        exact hp (by simp [K,hsupp _ hn])
      refine ⟨hx,?_⟩
      exact ⟨by linarith [hx.2,hy.1], by linarith [hx.1,hy.2]⟩)
  have hkInt : Integrable K ((volume : Measure ℝ).prod volume) :=
    hk.integrable_of_hasCompactSupport hkcompact
  let R : ℝ → ℂ := fun h => ∫ x, ⟪f x,f (x+h)⟫_ℂ
  have hR₀ : ∀ h ∉ Icc (-4:ℝ) 4, R h = 0 := by
    intro h hh
    unfold R
    suffices he : (fun x => ⟪f x,f (x+h)⟫_ℂ) = (fun _ : ℝ => (0:ℂ)) by rw [he,integral_zero]
    funext x
    by_cases hx : x ∈ Icc (-2:ℝ) 2
    · have hy : x+h ∉ Icc (-2:ℝ) 2 := by
        intro hy
        apply hh
        exact ⟨by linarith [hx.2,hy.1],by linarith [hx.1,hy.2]⟩
      simp [hsupp _ hy]
    · simp [hsupp _ hx]
  calc
    _ = ⟪(∫ x, f x),(∫ x, f x)⟫_ℂ := (inner_self_eq_norm_sq_to_K _).symm
    _ = ∫ x, ⟪f x,(∫ y, f y)⟫_ℂ := (integral_inner_left_dot f hfi _).symm
    _ = ∫ x, ∫ h, ⟪f x,f (x+h)⟫_ℂ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [integral_add_left_eq_self (μ := volume) (fun y => ⟪f x,f y⟫_ℂ) x,
          integral_inner hfi]
    _ = ∫ h, R h := integral_integral_swap hkInt
    _ = ∫ h in (-4:ℝ)..4, R h := by
      rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero hR₀).symm

theorem norm_square_shift_scalar_bound_dot (f : ℝ → H) (hf : Continuous f)
    (hsupp : ∀ x ∉ Icc (-2:ℝ) 2, f x = 0) :
    ‖∫ x, f x‖^2 ≤ ∫ h in (-4:ℝ)..4, ‖∫ x, ⟪f x,f (x+h)⟫_ℂ‖ := by
  have he := congrArg norm (norm_square_shift_expansion_dot f hf hsupp)
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at he
  rw [he]
  exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)

def relativeUnitaryDot (U : ℝ → H ≃ₗᵢ[ℂ] H) (h t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  (U (t+h)).trans (U t).symm

omit [CompleteSpace H] in
theorem relativeUnitary_apply_dot (U : ℝ → H ≃ₗᵢ[ℂ] H) (h t : ℝ) (v : H) :
    relativeUnitaryDot U h t v = (U t).symm (U (t+h) v) := rfl

omit [CompleteSpace H] in
/-- Literal right/left order of the difference, derived from isometry. -/
theorem relativeUnitary_inner_dot (U : ℝ → H ≃ₗᵢ[ℂ] H) (h t : ℝ) (v : H) :
    ⟪U t v,U (t+h) v⟫_ℂ = ⟪v,relativeUnitaryDot U h t v⟫_ℂ := by
  rw [relativeUnitary_apply_dot, ← (U t).inner_map_map v ((U t).symm (U (t+h) v)),
    LinearIsometryEquiv.apply_symm_apply]

noncomputable def shiftCharacterDot (a t : ℝ) : ℂ :=
  Complex.exp (((a*t:ℝ):ℂ)*Complex.I)

theorem shiftCharacter_norm_dot (a t : ℝ) : ‖shiftCharacterDot a t‖ = 1 := by
  unfold shiftCharacterDot
  rw [Complex.norm_exp]
  simp

theorem shiftCharacter_difference_dot (a t h : ℝ) :
    conj (shiftCharacterDot a t) * shiftCharacterDot a (t+h) = shiftCharacterDot a h := by
  unfold shiftCharacterDot
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp
  ring

noncomputable def shiftWeightDot (ψ : ℝ → ℂ) (h t : ℝ) : ℂ :=
  conj (ψ t) * ψ (t+h)

theorem shiftWeight_continuous_dot (ψ : ℝ → ℂ) (hψ : Continuous ψ) (h : ℝ) :
    Continuous (shiftWeightDot ψ h) := by
  unfold shiftWeightDot
  fun_prop

theorem shiftWeight_support_dot (ψ : ℝ → ℂ)
    (hsupp : ∀ t ∉ Icc (-2:ℝ) 2, ψ t=0) (h : ℝ) :
    ∀ t ∉ Icc (-2:ℝ) 2, shiftWeightDot ψ h t=0 := by
  intro t ht
  simp [shiftWeightDot,hsupp t ht]

omit [CompleteSpace H] in
/-- The character is constant in the integration variable after taking
a difference. This is the key scalar cancellation in the first expansion. -/
theorem oscillatory_unitary_shift_pair_dot
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (ψ : ℝ → ℂ) (a h t : ℝ) (v : H) :
    ⟪(ψ t*shiftCharacterDot a t) • U t v,
      (ψ (t+h)*shiftCharacterDot a (t+h)) • U (t+h) v⟫_ℂ =
    shiftCharacterDot a h * (shiftWeightDot ψ h t * ⟪v,relativeUnitaryDot U h t v⟫_ℂ) := by
  rw [inner_smul_left, inner_smul_right, relativeUnitary_inner_dot]
  simp only [map_mul, shiftWeightDot]
  calc
    _ = (conj (shiftCharacterDot a t)*shiftCharacterDot a (t+h)) *
      ((conj (ψ t)*ψ (t+h))*⟪v,relativeUnitaryDot U h t v⟫_ℂ) := by ring
    _ = _ := by rw [shiftCharacter_difference_dot]

/-- The scalar two-point correlation inequality after the first square.
It can be applied a second time with `a=0` and
`U=relativeUnitaryDot U h`, giving the manuscript's W_{h,k}. -/
theorem oscillatory_unitary_shift_scalar_bound_dot
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (ψ : ℝ → ℂ) (a : ℝ) (v : H)
    (hψ : Continuous ψ) (hU : Continuous (fun t => U t v))
    (hsupp : ∀ t ∉ Icc (-2:ℝ) 2, ψ t=0) :
    ‖∫ t, (ψ t*shiftCharacterDot a t) • U t v‖^2 ≤
    ∫ h in (-4:ℝ)..4,
      ‖∫ t, shiftWeightDot ψ h t * ⟪v,relativeUnitaryDot U h t v⟫_ℂ‖ := by
  let f : ℝ → H := fun t => (ψ t*shiftCharacterDot a t) • U t v
  have hc : Continuous (shiftCharacterDot a) := by
    unfold shiftCharacterDot
    fun_prop
  have hf : Continuous f := (hψ.mul hc).smul hU
  have hfs : ∀ t ∉ Icc (-2:ℝ) 2, f t=0 := by
    intro t ht
    simp [f,hsupp t ht]
  apply (norm_square_shift_scalar_bound_dot f hf hfs).trans
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro h hh
  have he : (∫ t, ⟪f t,f (t+h)⟫_ℂ) =
      shiftCharacterDot a h * (∫ t, shiftWeightDot ψ h t *
        ⟪v,relativeUnitaryDot U h t v⟫_ℂ) := by
    calc
      _ = ∫ t, shiftCharacterDot a h * (shiftWeightDot ψ h t *
          ⟪v,relativeUnitaryDot U h t v⟫_ℂ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun t =>
          oscillatory_unitary_shift_pair_dot U ψ a h t v)
      _ = _ := integral_const_mul _ _
  dsimp only
  rw [he,norm_mul,shiftCharacter_norm_dot,one_mul]

/-- A repeated application yields exactly the W_{h,k} orientation,
with the two conjugated complex bump pairs retained. -/
theorem relative_double_shift_scalar_bound_dot
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (ψ : ℝ → ℂ) (h : ℝ) (v : H)
    (hψ : Continuous ψ) (hsupp : ∀ t ∉ Icc (-2:ℝ) 2, ψ t=0)
    (hV : Continuous (fun t => relativeUnitaryDot U h t v)) :
    ‖∫ t, shiftWeightDot ψ h t • relativeUnitaryDot U h t v‖^2 ≤
    ∫ k in (-4:ℝ)..4, ‖∫ t,
      shiftWeightDot (shiftWeightDot ψ h) k t *
        ⟪v,relativeUnitaryDot (relativeUnitaryDot U h) k t v⟫_ℂ‖ := by
  simpa only [shiftCharacterDot,zero_mul, Complex.ofReal_zero, Complex.exp_zero,
    mul_one] using oscillatory_unitary_shift_scalar_bound_dot (relativeUnitaryDot U h)
      (shiftWeightDot ψ h) 0 v (shiftWeight_continuous_dot ψ hψ h)
      hV (shiftWeight_support_dot ψ hsupp h)

#print axioms norm_square_shift_expansion_dot
#print axioms norm_square_shift_scalar_bound_dot
#print axioms relativeUnitary_apply_dot
#print axioms relativeUnitary_inner_dot
#print axioms shiftCharacter_norm_dot
#print axioms shiftCharacter_difference_dot
#print axioms shiftWeight_continuous_dot
#print axioms shiftWeight_support_dot
#print axioms oscillatory_unitary_shift_pair_dot
#print axioms oscillatory_unitary_shift_scalar_bound_dot
#print axioms relative_double_shift_scalar_bound_dot

end Wigner.SupplementPV

