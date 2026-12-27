module
public import RateLocalize
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-! The radial derivative of a Hermite entry from its circle projection. -/
noncomputable section
namespace Wigner.Fock.Rate
open Real Set Filter MeasureTheory Topology
open scoped ComplexConjugate Interval

private theorem column_real (r : ℝ) (m : ℕ) (z : ℂ) :
    column (phase 1 r) m z = Complex.exp (-(r:ℂ)^2+(√2:ℂ)*(r:ℂ)*z) *
      ((√2:ℂ)*(r:ℂ)-z)^m := by
  rw [column,phase_sq zero_lt_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_one,
    show 2*r^2/2=r^2 by ring,phase,div_one]
  simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_pow]

private theorem column_deriv (r : ℝ) (m : ℕ) (z : ℂ) :
    HasDerivAt (fun x : ℝ => column (phase 1 x) (m+1) z)
      ((√2:ℂ)*(((m:ℂ)+1)*column (phase 1 r) m z-column (phase 1 r) (m+2) z)) r := by
  simp_rw [column_real]
  have hx : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 r := by
    simpa using (hasDerivAt_id' r).ofReal_comp
  have hw := hx.const_mul (√2:ℂ)
  have hf := (((hx.pow 2).neg.add (hw.mul_const z)).cexp).mul
    ((hw.sub_const z).pow (m+1))
  convert hf using 1
  have he : (√2:ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one, Nat.cast_ofNat,
    Nat.reduceSub,pow_one,mul_one,Pi.pow_apply]
  rw [show m+2=m+1+1 by omega,pow_succ _ (m+1),pow_succ _ m]
  linear_combination ((r:ℂ)*Complex.exp (-(r:ℂ)^2+(√2:ℂ)*(r:ℂ)*z) *
    ((√2:ℂ)*(r:ℂ)-z)^m * (z-(√2:ℂ)*(r:ℂ))) * he

private def integrand (n m : ℕ) (r θ : ℝ) :=
  conj (circleMap 0 1 θ)^n * column (phase 1 r) m (circleMap 0 1 θ)

private theorem integrand_continuous (n m : ℕ) : Continuous (Function.uncurry (integrand n m)) := by
  have hc := (continuous_circleMap 0 1).comp (continuous_snd (X:=ℝ))
  have hp : Continuous (fun x : ℝ × ℝ => phase 1 x.1) := by unfold phase;fun_prop
  exact ((Complex.conjCLE.continuous.comp hc).pow n).mul
    ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ((hp.norm.pow 2).div_const 2)).neg.add
        ((Complex.conjCLE.continuous.comp hp).mul hc))).mul ((hp.sub hc).pow m))

private theorem column_coeff (n m : ℕ) (r : ℝ) :
    coeff (column (phase 1 r) m) n = (((2*π)⁻¹:ℝ):ℂ) *
      ∫ θ in (0:ℝ)..(2*π), integrand n m r θ := by
  rw [←project_coeff (column_entire _ _),project,circleAverage,Complex.real_smul]
  rfl

private theorem slice_continuous {F : ℝ → ℝ → ℂ}
    (hc : Continuous (Function.uncurry F)) (x : ℝ) : Continuous (F x) :=
  hc.comp (f := fun t : ℝ => (x,t)) (continuous_const.prodMk continuous_id)

private theorem compact_deriv (F D : ℝ → ℝ → ℂ) (r : ℝ)
    (hF : Continuous (Function.uncurry F)) (hD : Continuous (Function.uncurry D))
    (hdiff : ∀ x θ, HasDerivAt (fun x => F x θ) (D x θ) x) :
    HasDerivAt (fun x => ∫ θ in (0:ℝ)..(2*π), F x θ) (∫ θ in (0:ℝ)..(2*π), D r θ) r := by
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a:=r-1) (b:=r+1)).prod
    (isCompact_uIcc (a:=0) (b:=2*π))).exists_bound_of_continuousOn hD.continuousOn
  have hb : ∀ᵐ θ : ℝ, θ ∈ Ι 0 (2*π) → ∀ x ∈ Icc (r-1) (r+1), ‖D x θ‖ ≤ B :=
    Eventually.of_forall fun θ hθ x hx => hB (x,θ) ⟨hx,uIoc_subset_uIcc hθ⟩
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (bound:=fun _ => B) (a:=0) (b:=2*π) (μ:=volume)
    (Icc_mem_nhds (by linarith) (by linarith) : Icc (r-1) (r+1) ∈ 𝓝 r)
    (Eventually.of_forall (fun x => (slice_continuous hF x).aestronglyMeasurable))
    ((slice_continuous hF r).intervalIntegrable _ _)
    (slice_continuous hD r).aestronglyMeasurable hb intervalIntegrable_const
    (Eventually.of_forall fun θ _ x _ => hdiff x θ)).2

set_option maxHeartbeats 450000 in
private theorem projected_deriv (n m : ℕ) (r : ℝ) :
    HasDerivAt (fun x : ℝ => coeff (column (phase 1 x) (m+1)) n)
      ((√2:ℂ)*(((m:ℂ)+1)*coeff (column (phase 1 r) m) n -
        coeff (column (phase 1 r) (m+2)) n)) r := by
  let F := integrand n (m+1)
  let D := fun x θ => (√2:ℂ)*(((m:ℂ)+1)*integrand n m x θ-integrand n (m+2) x θ)
  have hD : Continuous (Function.uncurry D) :=
    continuous_const.mul ((continuous_const.mul (integrand_continuous n m)).sub
      (integrand_continuous n (m+2)))
  have hf (k : ℕ) (x : ℝ) : Continuous (integrand n k x) :=
    slice_continuous (integrand_continuous n k) x
  have hdiff (x θ : ℝ) : HasDerivAt (fun x => F x θ) (D x θ) x := by
    apply HasDerivAt.congr_deriv ((column_deriv x m (circleMap 0 1 θ)).const_mul
      (conj (circleMap 0 1 θ)^n))
    unfold D integrand
    ring
  have h := compact_deriv F D r (integrand_continuous n (m+1)) hD hdiff
  simp_rw [column_coeff]
  apply HasDerivAt.congr_deriv (h.const_mul (((2*π)⁻¹:ℝ):ℂ))
  unfold D
  have hi : IntervalIntegrable (fun x => ((m:ℂ)+1)*integrand n m r x) volume 0 (2*π) :=
    (continuous_const.mul (hf m r)).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    hi
    ((hf (m+2) r).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  ring

theorem cross_radial_deriv (n m : ℕ) (r : ℝ) :
    HasDerivAt (fun x : ℝ => cross 1 x n (m+1))
      ((√2:ℂ)*((√((m:ℝ)+1):ℂ)*cross 1 r n m -
        (√((m:ℝ)+2):ℂ)*cross 1 r n (m+2))) r := by
  unfold cross
  apply HasDerivAt.congr_deriv ((projected_deriv n m r).const_mul _)
  have he : (√((m:ℝ)+1):ℂ)^2 = (m:ℂ)+1 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ)+1)
  have h1 : (√((m:ℝ)+1):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h2 : (√((m:ℝ)+2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hm : (√(m.factorial:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hfac : √((m+2).factorial:ℝ) = √((m:ℝ)+2)*√((m+1).factorial:ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using sqrt_fact (m+1)
  simp only [hfac,sqrt_fact,mul_one,Complex.ofReal_div,Complex.ofReal_mul]
  rw [←he]
  field_simp

#print axioms cross_radial_deriv
end Wigner.Fock.Rate
