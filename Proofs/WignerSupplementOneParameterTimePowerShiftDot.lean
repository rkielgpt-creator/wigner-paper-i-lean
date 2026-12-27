module
public import WignerSupplementOneParameterJointAnalyticDivisionDot
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators NNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Time-order division, with the first Taylor index shifted. The low
time coefficient germs may vanish on separate neighborhoods; their
joint all-order vanishing follows on the single actual analytic square. -/
theorem oneParamBiv_time_power_division_dot (f : ℝ → ℝ → E)
    (hf : AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2) 0) (m : ℕ)
    (hzero : ∀ i : ℕ, i < m →
      (fun y => ordinaryTaylorCoeffDot (fun x => f x y) i) =ᶠ[𝓝 0] 0) :
    ∃ g : ℝ → ℝ → E, AnalyticAt ℝ (fun z : ℝ × ℝ => g z.1 z.2) 0 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → f x y = x^m • g x y := by
  obtain ⟨C,K,hC,hK,hcoef⟩ := oneParamBivCoeff_analytic_geometric_dot f hf
  let a := ordinaryBivariateTaylorCoeffDot f
  let b := fun i j : ℕ => a (i+m) j
  have hcoef' (i j : ℕ) : ‖b i j‖ ≤ (C*K^m)*K^(i+j) := by
    calc
      _ ≤ C*K^((i+m)+j) := hcoef (i+m) j
      _ = _ := by rw [show (i+m)+j=m+(i+j) by omega,pow_add]; ring
  have hzeroCoeff (i j : ℕ) (hi : i < m) : a i j = 0 := by
    change ordinaryBivariateTaylorCoeffDot f i j = 0
    unfold ordinaryBivariateTaylorCoeffDot
    rw [ordinaryTaylorCoeff_congr_dot (hzero i hi)]
    simp [ordinaryTaylorCoeffDot]
  let g := oneParamBivArrayEvalDot b
  have hg : AnalyticAt ℝ (fun z : ℝ × ℝ => g z.1 z.2) 0 :=
    oneParamBivArray_analytic_dot b (C*K^m) K (by positivity) hK hcoef'
  obtain ⟨s,hs,hSum⟩ := ordinaryBivariateTaylor_iterated_hasSum_dot f hf
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hK' : 0 < K := zero_lt_one.trans_le hK
  let ρ := min ((s:ℝ)/2) (1/(2*K))
  have hρ : 0 < ρ := by dsimp [ρ]; exact lt_min (by positivity) (by positivity)
  refine ⟨g,hg,ρ,hρ,?_⟩
  intro x y hx hy
  have hρs : ρ < (s:ℝ) := (min_le_left _ _).trans_lt (by linarith)
  have hxs : ‖x‖₊ < s := by
    apply NNReal.coe_lt_coe.mp
    change ‖x‖ < (s:ℝ)
    rw [Real.norm_eq_abs]
    exact hx.trans_lt hρs
  have hys : ‖y‖₊ < s := by
    apply NNReal.coe_lt_coe.mp
    change ‖y‖ < (s:ℝ)
    rw [Real.norm_eq_abs]
    exact hy.trans_lt hρs
  obtain ⟨hOuter,hInner⟩ := hSum x y hxs hys
  have hI (i : ℕ) (hi : i < m) : ordinaryTaylorCoeffDot (fun t => f t y) i = 0 := by
    have hz (j : ℕ) : ordinaryBivariateTaylorCoeffDot f i j = 0 := hzeroCoeff i j hi
    have h : HasSum (fun _ : ℕ => (0:E)) (ordinaryTaylorCoeffDot (fun t => f t y) i) := by
      simpa only [hz,smul_zero] using hInner i
    exact h.unique hasSum_zero
  have hfinite : ∑ i ∈ Finset.range m, x^i • ordinaryTaylorCoeffDot (fun t => f t y) i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hI i (Finset.mem_range.mp hi),smul_zero]
  have hShift : HasSum (fun i : ℕ => x^(i+m) • ordinaryTaylorCoeffDot (fun t => f t y) (i+m))
      (f x y) := by
    simpa only [hfinite,sub_zero] using (hasSum_nat_add_iff' m).mpr hOuter
  have hkx : K*|x| ≤ 1/2 := by
    calc
      _ ≤ K*(1/(2*K)) := mul_le_mul_of_nonneg_left (hx.trans (min_le_right _ _)) hK'.le
      _ = _ := by field_simp [hK'.ne']
  have hky : K*|y| ≤ 1/2 := by
    calc
      _ ≤ K*(1/(2*K)) := mul_le_mul_of_nonneg_left (hy.trans (min_le_right _ _)) hK'.le
      _ = _ := by field_simp [hK'.ne']
  let A := fun k : ℕ × ℕ => (x^k.1*y^k.2) • b k.1 k.2
  have habs : Summable (fun k => ‖A k‖) :=
    oneParamBivArray_abs_dot b (C*K^m) K x y (by positivity) hK hcoef' hkx hky
  have hA : HasSum A (g x y) := habs.of_norm.hasSum
  have hFiber (i : ℕ) : HasSum (fun j => A (i,j))
      (x^i • ordinaryTaylorCoeffDot (fun t => f t y) (i+m)) := by
    simpa only [A,b,a,smul_smul] using (hInner (i+m)).const_smul (x^i)
  have hGrouped := hA.prod_fiberwise hFiber
  have hFinal : HasSum (fun i : ℕ => x^(i+m) • ordinaryTaylorCoeffDot (fun t => f t y) (i+m))
      (x^m • g x y) := by
    have heq : (fun i : ℕ => x^m • (x^i • ordinaryTaylorCoeffDot (fun t => f t y) (i+m))) =
        (fun i : ℕ => x^(i+m) • ordinaryTaylorCoeffDot (fun t => f t y) (i+m)) := by
      funext i
      rw [smul_smul,pow_add,mul_comm (x^m)]
    rw [← heq]
    exact hGrouped.const_smul (x^m)
  exact hShift.unique hFinal

/-- Actual ordinary coefficients of a real power monomial. -/
theorem oneParamOrdinaryTaylorCoeff_pow_dot (i j : ℕ) :
    ordinaryTaylorCoeffDot (fun t : ℝ => t^j) i = if i=j then 1 else 0 := by
  unfold ordinaryTaylorCoeffDot
  rw [iteratedDeriv_fun_pow_zero]
  by_cases h : i=j
  · subst i
    simp only [ite_true,smul_eq_mul]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  · simp [h]

theorem oneParamOrdinaryTaylorCoeff_mul_const_dot (f : ℝ → ℝ) (c : ℝ) (i : ℕ) :
    ordinaryTaylorCoeffDot (fun t => f t*c) i = ordinaryTaylorCoeffDot f i*c := by
  unfold ordinaryTaylorCoeffDot
  rw [iteratedDeriv_mul_const_field]
  simp only [smul_eq_mul]
  ring

theorem oneParamOrdinaryTaylorCoeff_finset_sum_dot {I : Type*} (s : Finset I)
    (f : I → ℝ → ℝ) (n : ℕ) (hf : ∀ i ∈ s, ContDiffAt ℝ n (f i) 0) :
    ordinaryTaylorCoeffDot (fun t => ∑ i ∈ s, f i t) n =
      ∑ i ∈ s, ordinaryTaylorCoeffDot (f i) n := by
  unfold ordinaryTaylorCoeffDot
  rw [iteratedDeriv_fun_sum hf,Finset.smul_sum]

/-- Multiplying by the time monomial shifts every actual ordinary
coefficient, without invoking a formal-series multiplication law. -/
theorem oneParamOrdinaryTaylorCoeff_pow_mul_shift_dot (f : ℝ → ℝ)
    (hf : ContDiffAt ℝ ∞ f 0) (m n : ℕ) :
    ordinaryTaylorCoeffDot (fun t => t^m*f t) (n+m) = ordinaryTaylorCoeffDot f n := by
  have hpow : ContDiffAt ℝ ∞ (fun t : ℝ => t^m) 0 := contDiffAt_id.pow _
  change ordinaryTaylorCoeffDot (fun t => t^m • f t) (n+m) = _
  rw [ordinaryTaylorCoeff_smul_dot _ _ _ hpow hf]
  rw [Finset.sum_eq_single m]
  · rw [oneParamOrdinaryTaylorCoeff_pow_dot]
    simp
  · intro j _ hj
    rw [oneParamOrdinaryTaylorCoeff_pow_dot,ite_eq_right hj,zero_smul]
  · intro hm
    exact (hm (Finset.mem_range.mpr (by omega))).elim

#check oneParamBiv_time_power_division_dot
#print axioms oneParamBiv_time_power_division_dot
#check oneParamOrdinaryTaylorCoeff_pow_dot
#print axioms oneParamOrdinaryTaylorCoeff_pow_dot
#check oneParamOrdinaryTaylorCoeff_mul_const_dot
#print axioms oneParamOrdinaryTaylorCoeff_mul_const_dot
#check oneParamOrdinaryTaylorCoeff_finset_sum_dot
#print axioms oneParamOrdinaryTaylorCoeff_finset_sum_dot
#check oneParamOrdinaryTaylorCoeff_pow_mul_shift_dot
#print axioms oneParamOrdinaryTaylorCoeff_pow_mul_shift_dot

end Wigner.Supplement51.Parametric
