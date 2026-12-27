module
public import WignerSupplementOneParameterSmithJointModuleDot
public import WignerSupplementOneParameterCoefficientModuleDot
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators

/-- The intrinsic Smith basis can be replaced by any given finite family of
original analytic generators. The change uses finitely many analytic germ
coefficients and one common actual parameter neighborhood. Consequently
the output coefficients are jointly analytic in time and parameter, with
an exact factorization on a common square. No new generator is inserted. -/
theorem oneParamOriginalModule_joint_decomposition_dot {I : Type*} {m : ℕ}
    (v : I → ℝ → Fin m → ℝ)
    (hv : ∀ i k, AnalyticAt ℝ (fun y => v i y k) 0) (S : Finset I)
    (f : ℝ → ℝ → Fin m → ℝ)
    (hf : ∀ k, AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2 k) 0)
    (hMem : ∀ i : ℕ, (fun k =>
      realAnalyticGermOfDot 0 (fun y => ordinaryTaylorCoeffDot (fun x => f x y k) i)
        (oneParamBiv_coefficient_analytic_dot _ (hf k) i)) ∈
      Submodule.span (RealAnalyticGermDot 0)
        (oneParameterCoefficientGermDot 0 v hv '' (↑S : Set I))) :
    ∃ c : S → ℝ → ℝ → ℝ,
      (∀ j, AnalyticAt ℝ (fun z : ℝ × ℝ => c j z.1 z.2) 0) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → ∀ k : Fin m,
        f x y k = ∑ j : S, c j x y * v j.1 y k := by
  classical
  let V := oneParameterCoefficientGermDot 0 v hv
  let N := Submodule.span (RealAnalyticGermDot 0) (V '' (↑S : Set I))
  obtain ⟨n,w,hw,hwMem,b,hb,ρ,hρ,heq⟩ := oneParamSmith_joint_module_dot f hf N hMem
  have hComb (i : Fin n) : ∃ a : S → RealAnalyticGermDot 0,
      (∑ j : S, a j • V j.1) = fun k => realAnalyticGermOfDot 0 (fun y => w i y k) (hw i k) :=
    (Submodule.mem_span_image_finset_iff_exists_fun (R:=RealAnalyticGermDot 0) (v:=V)).mp (hwMem i)
  let A (i : Fin n) := (hComb i).choose
  have hA (i : Fin n) : (∑ j : S, A i j • V j.1) =
      fun k => realAnalyticGermOfDot 0 (fun y => w i y k) (hw i k) :=
    (hComb i).choose_spec
  let a (i : Fin n) (j : S) := oneParamGermRepFunDot 0 (A i j)
  have ha (i : Fin n) (j : S) : AnalyticAt ℝ (a i j) 0 := oneParamGermRep_analytic_dot _ _
  have haGerm (i : Fin n) (j : S) : realAnalyticGermOfDot 0 (a i j) (ha i j) = A i j :=
    oneParamGermRep_eq_dot _ _
  have hW (i : Fin n) (k : Fin m) :
      (fun y => w i y k) =ᶠ[𝓝 0] fun y => ∑ j : S, a i j y * v j.1 y k := by
    have hcoord := congrArg (fun u : Fin m → RealAnalyticGermDot 0 => u k) (hA i)
    have hGerm : realAnalyticGermOfDot 0 (fun y => w i y k) (hw i k) =
        ∑ j : S, realAnalyticGermOfDot 0 (a i j) (ha i j) *
          realAnalyticGermOfDot 0 (fun y => v j.1 y k) (hv j.1 k) := by
      symm
      simpa only [haGerm,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,V,oneParameterCoefficientGermDot] using hcoord
    exact (oneParamGerm_sumMul_iff_eventuallyEq_dot 0 (fun y => w i y k) (hw i k)
      (a i) (fun j y => v j.1 y k) (ha i) (fun j => hv j.1 k)).mp hGerm
  have hWAll : ∀ᶠ y in 𝓝 (0:ℝ), ∀ i : Fin n, ∀ k : Fin m,
      w i y k = ∑ j : S, a i j y * v j.1 y k :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hW i))
  let c (j : S) (x y : ℝ) := ∑ i : Fin n, b i x y * a i j y
  have hc (j : S) : AnalyticAt ℝ (fun z : ℝ × ℝ => c j z.1 z.2) 0 := by
    unfold c
    apply Finset.analyticAt_fun_sum
    intro i _
    have hA' : AnalyticAt ℝ (fun z : ℝ × ℝ => a i j z.2) 0 :=
      (ha i j).compContinuousLinearMap (u:=ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact (hb i).mul hA'
  refine ⟨c,hc,?_⟩
  apply oneParam_eventually_square_dot (P := fun z => ∀ k : Fin m,
    f z.1 z.2 k = ∑ j : S, c j z.1 z.2 * v j.1 z.2 k)
  have hsnd : Tendsto (fun z : ℝ × ℝ => z.2) (𝓝 0) (𝓝 0) :=
    continuous_snd.continuousAt.tendsto
  have hfLocal : ∀ᶠ z in 𝓝 (0:ℝ × ℝ), ∀ k : Fin m,
      f z.1 z.2 k = ∑ i : Fin n, b i z.1 z.2 * w i z.2 k :=
    oneParam_square_eventually_dot (P := fun z => ∀ k : Fin m,
      f z.1 z.2 k = ∑ i : Fin n, b i z.1 z.2 * w i z.2 k) hρ heq
  filter_upwards [hfLocal,hsnd.eventually hWAll] with z hz hwz
  intro k
  rw [hz k]
  calc
    _ = ∑ i : Fin n, b i z.1 z.2 * (∑ j : S, a i j z.2 * v j.1 z.2 k) := by
      simp only [hwz]
    _ = ∑ i : Fin n, ∑ j : S, (b i z.1 z.2 * a i j z.2) * v j.1 z.2 k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j : S, ∑ i : Fin n, (b i z.1 z.2 * a i j z.2) * v j.1 z.2 k :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      unfold c
      rw [Finset.sum_mul]

#check oneParamOriginalModule_joint_decomposition_dot
#print axioms oneParamOriginalModule_joint_decomposition_dot

end Wigner.Supplement51.Parametric
