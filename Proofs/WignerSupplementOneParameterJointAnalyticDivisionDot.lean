module
public import WignerSupplementOneParameterBivariateArrayDot
public import WignerSupplementOneParameterBivariateCoefficientGeometryDot
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology NNReal ENNReal BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Divisibility of each parameter-dependent Taylor coefficient by the
centered parameter power implies the low second-index Taylor coefficients
vanish. The local factorization is allowed to use a different neighborhood
at each index. -/
theorem oneParamBiv_low_coeff_zero_dot (f : ℝ → ℝ → E)
    (hf : AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2) 0) (m : ℕ)
    (hDiv : ∀ i : ℕ, ∃ g : ℝ → E, AnalyticAt ℝ g 0 ∧
      (fun y => ordinaryTaylorCoeffDot (fun x => f x y) i) =ᶠ[𝓝 0]
        fun y => y^m • g y) :
    ∀ i j : ℕ, j < m → ordinaryBivariateTaylorCoeffDot f i j = 0 := by
  obtain ⟨p,r,hp⟩ := hf
  intro i j hj
  obtain ⟨q,hq⟩ := paperBiv_xCoeff_powerSeries_y_sameRadius_dot f p r hp i
  obtain ⟨g,hg,heq⟩ := hDiv i
  have horder : (m:ℕ∞) ≤ analyticOrderAt (fun y => ordinaryTaylorCoeffDot (fun x => f x y) i) 0 :=
    (natCast_le_analyticOrderAt hq.analyticAt).mpr
      ⟨g,hg,by simpa only [sub_zero] using! heq⟩
  have hzero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hq.analyticAt).mp horder j hj
  change (j.factorial:ℝ)⁻¹ • iteratedDeriv j (fun y => ordinaryTaylorCoeffDot (fun x => f x y) i) 0 = 0
  rw [hzero,smul_zero]

/-- Actual jointly analytic division by the parameter coordinate, without
division at zero. A geometric shifted array defines one genuine analytic
quotient. Absolute summability and finite zero prefixes establish the
factorization on one common square, including the parameter hyperplane. -/
theorem oneParamBiv_center_power_division_dot (f : ℝ → ℝ → E)
    (hf : AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2) 0) (m : ℕ)
    (hzero : ∀ i j : ℕ, j < m → ordinaryBivariateTaylorCoeffDot f i j = 0) :
    ∃ g : ℝ → ℝ → E, AnalyticAt ℝ (fun z : ℝ × ℝ => g z.1 z.2) 0 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → f x y = y^m • g x y := by
  obtain ⟨C,K,hC,hK,hcoef⟩ := oneParamBivCoeff_analytic_geometric_dot f hf
  let a := ordinaryBivariateTaylorCoeffDot f
  let b := fun i j : ℕ => a i (j+m)
  have hcoef' (i j : ℕ) : ‖b i j‖ ≤ (C*K^m)*K^(i+j) := by
    calc
      _ ≤ C*K^(i+(j+m)) := hcoef i (j+m)
      _ = _ := by rw [show i+(j+m)=m+(i+j) by omega,pow_add]; ring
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
  have hFiber (i : ℕ) : HasSum (fun j => A (i,j)) (∑' j : ℕ, A (i,j)) :=
    (habs.of_norm.prod_factor i).hasSum
  have hShift (i : ℕ) : HasSum (fun j : ℕ => y^(j+m) • a i (j+m))
      (ordinaryTaylorCoeffDot (fun t => f t y) i) := by
    have hfinite : ∑ j ∈ Finset.range m, y^j • a i j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hz : a i j = 0 := hzero i j (Finset.mem_range.mp hj)
      rw [hz,smul_zero]
    have hbase : HasSum (fun j : ℕ => y^j • a i j)
        (ordinaryTaylorCoeffDot (fun t => f t y) i) := hInner i
    simpa only [hfinite,sub_zero] using (hasSum_nat_add_iff' m).mpr hbase
  have hId (i : ℕ) : y^m • (∑' j : ℕ, A (i,j)) =
      x^i • ordinaryTaylorCoeffDot (fun t => f t y) i := by
    have hScaled := (hFiber i).const_smul (y^m)
    have hShift' := (hShift i).const_smul (x^i)
    have heq : (fun j : ℕ => y^m • A (i,j)) =
        (fun j : ℕ => x^i • (y^(j+m) • a i (j+m))) := by
      funext j
      simp only [A,b,smul_smul,pow_add]
      rw [show y^m*(x^i*y^j)=x^i*(y^j*y^m) by ring]
    rw [heq] at hScaled
    exact hScaled.unique hShift'
  have hGrouped := hA.prod_fiberwise hFiber
  have hFinal : HasSum (fun i : ℕ => x^i • ordinaryTaylorCoeffDot (fun t => f t y) i)
      (y^m • g x y) := by
    simpa only [hId] using hGrouped.const_smul (y^m)
  exact hOuter.unique hFinal

theorem oneParamBiv_joint_from_coefficient_germs_dot (f : ℝ → ℝ → E)
    (hf : AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2) 0) (m : ℕ)
    (hDiv : ∀ i : ℕ, ∃ g : ℝ → E, AnalyticAt ℝ g 0 ∧
      (fun y => ordinaryTaylorCoeffDot (fun x => f x y) i) =ᶠ[𝓝 0]
        fun y => y^m • g y) :
    ∃ g : ℝ → ℝ → E, AnalyticAt ℝ (fun z : ℝ × ℝ => g z.1 z.2) 0 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → f x y = y^m • g x y :=
  oneParamBiv_center_power_division_dot f hf m (oneParamBiv_low_coeff_zero_dot f hf m hDiv)

/-- The missing-rank coordinates vanish on a common square, not merely
one varying neighborhood for each parameter-dependent Taylor coefficient. -/
theorem oneParamBiv_joint_zero_from_coefficient_germs_dot (f : ℝ → ℝ → E)
    (hf : AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2) 0)
    (hzero : ∀ i : ℕ, (fun y => ordinaryTaylorCoeffDot (fun x => f x y) i) =ᶠ[𝓝 0] 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → f x y = 0 := by
  have hCoeff (i j : ℕ) : ordinaryBivariateTaylorCoeffDot f i j = 0 := by
    unfold ordinaryBivariateTaylorCoeffDot
    rw [ordinaryTaylorCoeff_congr_dot (hzero i)]
    simp [ordinaryTaylorCoeffDot]
  obtain ⟨s,hs,hSum⟩ := ordinaryBivariateTaylor_iterated_hasSum_dot f hf
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  refine ⟨(s:ℝ)/2,by positivity,?_⟩
  intro x y hx hy
  have hxs : ‖x‖₊ < s := by
    apply NNReal.coe_lt_coe.mp
    change ‖x‖ < (s:ℝ)
    rw [Real.norm_eq_abs]
    exact hx.trans_lt (by linarith)
  have hys : ‖y‖₊ < s := by
    apply NNReal.coe_lt_coe.mp
    change ‖y‖ < (s:ℝ)
    rw [Real.norm_eq_abs]
    exact hy.trans_lt (by linarith)
  obtain ⟨hOuter,hInner⟩ := hSum x y hxs hys
  have hI (i : ℕ) : ordinaryTaylorCoeffDot (fun t => f t y) i = 0 := by
    have h : HasSum (fun _ : ℕ => (0:E)) (ordinaryTaylorCoeffDot (fun t => f t y) i) := by
      simpa only [hCoeff,smul_zero] using hInner i
    exact h.unique hasSum_zero
  have h : HasSum (fun _ : ℕ => (0:E)) (f x y) := by
    simpa only [hI,smul_zero] using hOuter
  exact h.unique hasSum_zero

#check oneParamBiv_low_coeff_zero_dot
#print axioms oneParamBiv_low_coeff_zero_dot
#check oneParamBiv_center_power_division_dot
#print axioms oneParamBiv_center_power_division_dot
#check oneParamBiv_joint_from_coefficient_germs_dot
#print axioms oneParamBiv_joint_from_coefficient_germs_dot
#check oneParamBiv_joint_zero_from_coefficient_germs_dot
#print axioms oneParamBiv_joint_zero_from_coefficient_germs_dot

end Wigner.Supplement51.Parametric
