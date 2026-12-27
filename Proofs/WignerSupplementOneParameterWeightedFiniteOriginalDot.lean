module
public import WignerSupplementOneParameterOriginalJointModuleDot
public import WignerSupplementOneParameterTimePowerShiftDot
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators ContDiff

/-- The literal finite ordinary time Taylor polynomial, with actual
parameter-dependent ordinary coefficient functions. -/
def oneParamTimePolynomialDot (f : ℝ → ℝ → ℝ) (m : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, x^j * ordinaryTaylorCoeffDot (fun t => f t y) j

def oneParamTimeResidualDot (f : ℝ → ℝ → ℝ) (m : ℕ) (x y : ℝ) : ℝ :=
  f x y - oneParamTimePolynomialDot f m x y

theorem oneParamTimePolynomial_analytic_dot (f : ℝ → ℝ → ℝ)
    (hf : AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2) 0) (m : ℕ) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => oneParamTimePolynomialDot f m z.1 z.2) 0 := by
  unfold oneParamTimePolynomialDot
  apply Finset.analyticAt_fun_sum
  intro j _
  have hx : AnalyticAt ℝ (fun z : ℝ × ℝ => z.1) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (0 : ℝ × ℝ)
  have hy : AnalyticAt ℝ (fun z : ℝ × ℝ => ordinaryTaylorCoeffDot (fun t => f t z.2) j) 0 :=
    (oneParamBiv_coefficient_analytic_dot f hf j).compContinuousLinearMap
      (x := (0 : ℝ × ℝ)) (u:=ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact (hx.pow j).mul hy

theorem oneParamTimePolynomial_slice_analytic_dot (f : ℝ → ℝ → ℝ) (m : ℕ) (y : ℝ) :
    AnalyticAt ℝ (fun t => oneParamTimePolynomialDot f m t y) 0 := by
  unfold oneParamTimePolynomialDot
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (analyticAt_id.pow j).mul analyticAt_const

theorem oneParamTimePolynomial_coeff_dot (f : ℝ → ℝ → ℝ) (m i : ℕ) (y : ℝ) :
    ordinaryTaylorCoeffDot (fun t => oneParamTimePolynomialDot f m t y) i =
      if i < m then ordinaryTaylorCoeffDot (fun t => f t y) i else 0 := by
  have hterm : ∀ j ∈ Finset.range m, ContDiffAt ℝ i
      (fun t : ℝ => t^j*ordinaryTaylorCoeffDot (fun x => f x y) j) 0 := by
    intro j _
    exact (contDiffAt_id.pow j).mul contDiffAt_const
  unfold oneParamTimePolynomialDot
  rw [oneParamOrdinaryTaylorCoeff_finset_sum_dot _ _ _ hterm]
  simp_rw [oneParamOrdinaryTaylorCoeff_mul_const_dot,oneParamOrdinaryTaylorCoeff_pow_dot]
  by_cases hi : i < m
  · rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj),zero_mul]
    · intro h
      exact (h (Finset.mem_range.mpr hi)).elim
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : i ≠ j := by
      intro h
      apply hi
      rw [h]
      exact Finset.mem_range.mp hj
    rw [ite_eq_right hne,zero_mul]

theorem oneParamTimeResidual_coeff_eventually_dot (f : ℝ → ℝ → ℝ)
    (hf : AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2) 0) (m i : ℕ) :
    (fun y => ordinaryTaylorCoeffDot (fun t => oneParamTimeResidualDot f m t y) i) =ᶠ[𝓝 0]
      fun y => if i < m then 0 else ordinaryTaylorCoeffDot (fun t => f t y) i := by
  filter_upwards [oneParamBiv_slices_eventually_analytic_dot f hf] with y hy
  have h1 : ContDiffAt ℝ i (fun t => f t y) 0 := hy.contDiffAt
  have h2 : ContDiffAt ℝ i (fun t => oneParamTimePolynomialDot f m t y) 0 :=
    (oneParamTimePolynomial_slice_analytic_dot f m y).contDiffAt
  have heq : ordinaryTaylorCoeffDot (fun t => oneParamTimeResidualDot f m t y) i =
      ordinaryTaylorCoeffDot (fun t => f t y) i -
        ordinaryTaylorCoeffDot (fun t => oneParamTimePolynomialDot f m t y) i := by
    unfold oneParamTimeResidualDot ordinaryTaylorCoeffDot
    rw [iteratedDeriv_fun_sub h1 h2,smul_sub]
  rw [heq,oneParamTimePolynomial_coeff_dot]
  by_cases hi : i < m
  · simp only [ite_eq_left hi,sub_self]
  · simp only [ite_eq_right hi,sub_zero]

/-- The time Taylor tail is divided by the appropriate time power on an
actual common square; its actual coefficient germs are the original
coefficients shifted by that power. -/
theorem oneParamTimeTail_analytic_shift_dot (f : ℝ → ℝ → ℝ)
    (hf : AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2) 0) (m : ℕ) :
    ∃ g : ℝ → ℝ → ℝ, AnalyticAt ℝ (fun z : ℝ × ℝ => g z.1 z.2) 0 ∧
      (∀ᶠ z in 𝓝 (0:ℝ × ℝ), oneParamTimeResidualDot f m z.1 z.2 = z.1^m * g z.1 z.2) ∧
      ∀ i : ℕ, (fun y => ordinaryTaylorCoeffDot (fun t => g t y) i) =ᶠ[𝓝 0]
        fun y => ordinaryTaylorCoeffDot (fun t => f t y) (i+m) := by
  have hRes : AnalyticAt ℝ (fun z : ℝ × ℝ => oneParamTimeResidualDot f m z.1 z.2) 0 :=
    hf.sub (oneParamTimePolynomial_analytic_dot f hf m)
  have hLow (i : ℕ) (hi : i < m) :
      (fun y => ordinaryTaylorCoeffDot (fun t => oneParamTimeResidualDot f m t y) i) =ᶠ[𝓝 0] 0 := by
    simpa only [ite_eq_left hi] using! oneParamTimeResidual_coeff_eventually_dot f hf m i
  obtain ⟨g,hg,ρ,hρ,hEq⟩ := oneParamBiv_time_power_division_dot
    (oneParamTimeResidualDot f m) hRes m hLow
  refine ⟨g,hg,oneParam_square_eventually_dot hρ (fun x y hx hy => by
    simpa only [smul_eq_mul] using hEq x y hx hy),?_⟩
  intro i
  have hySmall : ∀ᶠ y in 𝓝 (0:ℝ), |y| ≤ ρ := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hρ] with y hy
    have h : |y| < ρ := by simpa [Metric.mem_ball,Real.dist_eq] using hy
    exact h.le
  filter_upwards [oneParamTimeResidual_coeff_eventually_dot f hf m (i+m),
    oneParamBiv_slices_eventually_analytic_dot g hg,hySmall] with y hR hG hy
  have heq : (fun x => oneParamTimeResidualDot f m x y) =ᶠ[𝓝 0] fun x => x^m*g x y := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hρ] with x hx
    have hx' : |x| < ρ := by simpa [Metric.mem_ball,Real.dist_eq] using hx
    simpa only [smul_eq_mul] using hEq x y hx'.le hy
  have hC := ordinaryTaylorCoeff_congr_dot heq (i+m)
  rw [oneParamOrdinaryTaylorCoeff_pow_mul_shift_dot _ hG.contDiffAt m i] at hC
  have hnot : ¬ i+m < m := by omega
  rw [ite_eq_right hnot] at hR
  exact hC.symm.trans hR

/-- Rank-drop-safe finite original analytic coefficient family, with the
correct one-axis time weights, at an arbitrary joint analytic origin.
Every original time coefficient up to the stabilized level is retained;
the normalized factor multiplying each is jointly analytic and equals
one at time zero. The factorization holds on one common closed square. -/
theorem oneParamTimeWeighted_finite_original_dot {d : ℕ}
    (f : ℝ → ℝ → Fin d → ℝ)
    (hf : ∀ k, AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2 k) 0) :
    ∃ N : ℕ, ∃ c : (Finset.range (N+1)) → ℝ → ℝ → ℝ,
      (∀ j, AnalyticAt ℝ (fun z : ℝ × ℝ => c j z.1 z.2) 0) ∧
      (∀ j y, c j 0 y = 1) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → ∀ k : Fin d,
        f x y k = ∑ j : Finset.range (N+1), x^j.1*c j x y*
          ordinaryTaylorCoeffDot (fun t => f t y k) j.1 := by
  classical
  let v (i : ℕ) (y : ℝ) (k : Fin d) := ordinaryTaylorCoeffDot (fun x => f x y k) i
  have hv (i : ℕ) (k : Fin d) : AnalyticAt ℝ (fun y => v i y k) 0 :=
    oneParamBiv_coefficient_analytic_dot _ (hf k) i
  let V := oneParameterCoefficientGermDot 0 v hv
  let : IsNoetherianRing (RealAnalyticGermDot 0) := realAnalyticGerm_noetherian_dot 0
  obtain ⟨N,hN⟩ := oneAxisFilteredSpan_stabilizes_dot (R:=RealAnalyticGermDot 0) V (fun i => i)
  let m := N+1
  let S := Finset.range m
  have hSpan : oneAxisFilteredSpanDot (RealAnalyticGermDot 0) V (fun i => i) N =
      Submodule.span (RealAnalyticGermDot 0) (V '' (↑S : Set ℕ)) := by
    change Submodule.span (RealAnalyticGermDot 0) (V '' {i : ℕ | i ≤ N}) = _
    rw [show {i : ℕ | i ≤ N} = (↑S : Set ℕ) by
      ext i
      simp [S,m]]
  have hOrig (i : ℕ) : V (i+m) ∈ Submodule.span (RealAnalyticGermDot 0) (V '' (↑S : Set ℕ)) := by
    have hi : V (i+m) ∈ oneAxisFilteredSpanDot (RealAnalyticGermDot 0) V (fun i => i) (i+m) :=
      Submodule.subset_span ⟨i+m,(show i+m ≤ i+m from le_rfl),rfl⟩
    have hle : N ≤ i+m := by dsimp [m]; omega
    rw [hN _,min_eq_right hle,hSpan] at hi
    exact hi
  have hTail (k : Fin d) := oneParamTimeTail_analytic_shift_dot (fun x y => f x y k) (hf k) m
  let g (k : Fin d) := (hTail k).choose
  let G (x y : ℝ) (k : Fin d) := g k x y
  have hg (k : Fin d) : AnalyticAt ℝ (fun z : ℝ × ℝ => G z.1 z.2 k) 0 :=
    (hTail k).choose_spec.1
  have hFactor (k : Fin d) :
      ∀ᶠ z in 𝓝 (0:ℝ × ℝ), oneParamTimeResidualDot (fun x y => f x y k) m z.1 z.2 =
        z.1^m*G z.1 z.2 k := (hTail k).choose_spec.2.1
  have hCoeff (k : Fin d) (i : ℕ) :
      (fun y => ordinaryTaylorCoeffDot (fun x => G x y k) i) =ᶠ[𝓝 0] fun y => v (i+m) y k :=
    (hTail k).choose_spec.2.2 i
  have hVec (i : ℕ) : (fun k => realAnalyticGermOfDot 0
      (fun y => ordinaryTaylorCoeffDot (fun x => G x y k) i)
      (oneParamBiv_coefficient_analytic_dot _ (hg k) i)) = V (i+m) := by
    funext k
    apply Subtype.ext
    change ((fun y => ordinaryTaylorCoeffDot (fun x => G x y k) i) : Germ (𝓝 (0:ℝ)) ℝ) =
      ((fun y => v (i+m) y k) : Germ (𝓝 (0:ℝ)) ℝ)
    exact Germ.coe_eq.mpr (hCoeff k i)
  have hMem (i : ℕ) : (fun k => realAnalyticGermOfDot 0
      (fun y => ordinaryTaylorCoeffDot (fun x => G x y k) i)
      (oneParamBiv_coefficient_analytic_dot _ (hg k) i)) ∈
      Submodule.span (RealAnalyticGermDot 0) (V '' (↑S : Set ℕ)) := by
    rw [hVec]
    exact hOrig i
  obtain ⟨b,hb,ρ,hρ,hB⟩ := oneParamOriginalModule_joint_decomposition_dot v hv S G hg hMem
  let c (j : S) (x y : ℝ) := 1+x^(m-j.1)*b j x y
  have hc (j : S) : AnalyticAt ℝ (fun z : ℝ × ℝ => c j z.1 z.2) 0 := by
    have hx : AnalyticAt ℝ (fun z : ℝ × ℝ => z.1) 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (0 : ℝ × ℝ)
    exact analyticAt_const.add ((hx.pow (m-j.1)).mul (hb j))
  have hc0 (j : S) (y : ℝ) : c j 0 y = 1 := by
    have hpos : 0 < m-j.1 := Nat.sub_pos_of_lt (Finset.mem_range.mp j.2)
    simp only [c,zero_pow hpos.ne',zero_mul,add_zero]
  refine ⟨N,c,hc,hc0,?_⟩
  apply oneParam_eventually_square_dot (P := fun z => ∀ k : Fin d,
    f z.1 z.2 k = ∑ j : S, z.1^j.1 * c j z.1 z.2 * v j.1 z.2 k)
  have hFactorAll := Filter.eventually_all.mpr hFactor
  have hBLocal : ∀ᶠ z in 𝓝 (0:ℝ × ℝ), ∀ k : Fin d,
      G z.1 z.2 k = ∑ j : S, b j z.1 z.2 * v j.1 z.2 k :=
    oneParam_square_eventually_dot hρ hB
  filter_upwards [hFactorAll,hBLocal] with z hF hG
  intro k
  have hRes := hF k
  change f z.1 z.2 k-oneParamTimePolynomialDot (fun x y => f x y k) m z.1 z.2 = z.1^m*G z.1 z.2 k at hRes
  calc
    _ = oneParamTimePolynomialDot (fun x y => f x y k) m z.1 z.2 + z.1^m*G z.1 z.2 k := by
      linarith only [hRes]
    _ = (∑ j : S, z.1^j.1 * v j.1 z.2 k) +
        z.1^m*(∑ j : S, b j z.1 z.2 * v j.1 z.2 k) := by
      rw [hG k]
      unfold oneParamTimePolynomialDot
      rw [← Finset.sum_coe_sort (s:=S)]
    _ = _ := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hj : j.1 ≤ m := le_of_lt (Finset.mem_range.mp j.2)
      have hpow : z.1^m = z.1^j.1*z.1^(m-j.1) := by
        rw [← pow_add,Nat.add_sub_of_le hj]
      rw [hpow]
      unfold c
      ring

#check oneParamTimePolynomialDot
#print axioms oneParamTimePolynomialDot
#check oneParamTimeResidualDot
#print axioms oneParamTimeResidualDot
#check oneParamTimePolynomial_analytic_dot
#print axioms oneParamTimePolynomial_analytic_dot
#check oneParamTimePolynomial_slice_analytic_dot
#print axioms oneParamTimePolynomial_slice_analytic_dot
#check oneParamTimePolynomial_coeff_dot
#print axioms oneParamTimePolynomial_coeff_dot
#check oneParamTimeResidual_coeff_eventually_dot
#print axioms oneParamTimeResidual_coeff_eventually_dot
#check oneParamTimeTail_analytic_shift_dot
#print axioms oneParamTimeTail_analytic_shift_dot
#check oneParamTimeWeighted_finite_original_dot
#print axioms oneParamTimeWeighted_finite_original_dot

end Wigner.Supplement51.Parametric
