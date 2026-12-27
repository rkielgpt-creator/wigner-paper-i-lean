module
public import WignerSupplementOneParameterGermSmithDot
public import WignerSupplementBivariateTaylorConvergenceDot
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Order.Filter.Finite
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Module Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators ContDiff

/-- Fix one actual analytic representative of each analytic germ. All
identities below are germ equality or finite common neighborhoods, not
pointwise equalities of arbitrary chosen representatives. -/
def oneParamGermRepFunDot (p : ℝ) (a : RealAnalyticGermDot p) : ℝ → ℝ :=
  (realAnalyticGerm_rep_dot p a).choose

theorem oneParamGermRep_analytic_dot (p : ℝ) (a : RealAnalyticGermDot p) :
    AnalyticAt ℝ (oneParamGermRepFunDot p a) p :=
  (realAnalyticGerm_rep_dot p a).choose_spec.choose

theorem oneParamGermRep_eq_dot (p : ℝ) (a : RealAnalyticGermDot p) :
    realAnalyticGermOfDot p (oneParamGermRepFunDot p a) (oneParamGermRep_analytic_dot p a) = a :=
  (realAnalyticGerm_rep_dot p a).choose_spec.choose_spec

/-- Finite products and sums of actual analytic representatives transfer
exactly to eventual equality and conversely. -/
theorem oneParamGerm_sumMul_iff_eventuallyEq_dot {J : Type*} [Fintype J]
    (p : ℝ) (f : ℝ → ℝ) (hf : AnalyticAt ℝ f p)
    (g h : J → ℝ → ℝ) (hg : ∀ j, AnalyticAt ℝ (g j) p) (hh : ∀ j, AnalyticAt ℝ (h j) p) :
    realAnalyticGermOfDot p f hf =
      ∑ j, realAnalyticGermOfDot p (g j) (hg j) * realAnalyticGermOfDot p (h j) (hh j) ↔
      f =ᶠ[𝓝 p] fun y => ∑ j, g j y * h j y := by
  classical
  let A := ∑ j, realAnalyticGermOfDot p (g j) (hg j) * realAnalyticGermOfDot p (h j) (hh j)
  have hval : (realAnalyticGermRingDot p).subtype A =
      ((fun y : ℝ => ∑ j, g j y * h j y) : Germ (𝓝 p) ℝ) := by
    unfold A
    rw [map_sum]
    simp only [map_mul]
    have hfun : (fun y : ℝ => ∑ j, g j y * h j y) = ∑ j, g j * h j := by
      funext y
      simp only [Finset.sum_apply,Pi.mul_apply]
    rw [hfun]
    change (∑ j, (g j : Germ (𝓝 p) ℝ) * (h j : Germ (𝓝 p) ℝ)) =
      (Germ.coeRingHom (𝓝 p)) (∑ j, g j * h j)
    simp only [map_sum,map_mul]
    rfl
  change realAnalyticGermOfDot p f hf = A ↔ _
  constructor
  · intro heq
    apply Germ.coe_eq.mp
    exact (congrArg (realAnalyticGermRingDot p).subtype heq).trans hval
  · intro heq
    apply Subtype.ext
    change (f : Germ (𝓝 p) ℝ) = (realAnalyticGermRingDot p).subtype A
    rw [hval]
    exact Germ.coe_eq.mpr heq

section BasisRealization
variable {m : ℕ}
variable (B : Basis (Fin m) (RealAnalyticGermDot 0) (Fin m → RealAnalyticGermDot 0))

def oneParamBasisForwardDot (k j : Fin m) : ℝ → ℝ :=
  oneParamGermRepFunDot 0 (B.repr (Pi.single j 1) k)

def oneParamBasisBackwardDot (j k : Fin m) : ℝ → ℝ :=
  oneParamGermRepFunDot 0 (B k j)

theorem oneParamBasisForward_analytic_dot (k j : Fin m) :
    AnalyticAt ℝ (oneParamBasisForwardDot B k j) 0 :=
  oneParamGermRep_analytic_dot _ _

theorem oneParamBasisBackward_analytic_dot (j k : Fin m) :
    AnalyticAt ℝ (oneParamBasisBackwardDot B j k) 0 :=
  oneParamGermRep_analytic_dot _ _

theorem oneParamBasisForward_germ_dot (k j : Fin m) :
    realAnalyticGermOfDot 0 (oneParamBasisForwardDot B k j)
      (oneParamBasisForward_analytic_dot B k j) = B.repr (Pi.single j 1) k :=
  oneParamGermRep_eq_dot _ _

theorem oneParamBasisBackward_germ_dot (j k : Fin m) :
    realAnalyticGermOfDot 0 (oneParamBasisBackwardDot B j k)
      (oneParamBasisBackward_analytic_dot B j k) = B k j :=
  oneParamGermRep_eq_dot _ _

/-- The forward matrix and the backward matrix are actual pointwise
inverses near the base parameter. Only a finite intersection of
neighborhoods is used. -/
theorem oneParamBasis_matrix_inverse_dot :
    ∀ᶠ y in 𝓝 (0:ℝ), ∀ j k : Fin m,
      ∑ l : Fin m, oneParamBasisForwardDot B l k y * oneParamBasisBackwardDot B j l y =
        if j=k then 1 else 0 := by
  classical
  apply Filter.eventually_all.mpr
  intro j
  apply Filter.eventually_all.mpr
  intro k
  let δ : ℝ → ℝ := fun _ => if j=k then 1 else 0
  have hδ : AnalyticAt ℝ δ 0 := analyticAt_const
  have hδGerm : realAnalyticGermOfDot 0 δ hδ = (Pi.single k 1 : Fin m → RealAnalyticGermDot 0) j := by
    rw [Pi.single_apply]
    by_cases h : j=k
    · simpa only [δ,ite_eq_left h] using
        (show realAnalyticGermOfDot 0 (fun _ => (1:ℝ)) analyticAt_const = 1 from rfl)
    · simpa only [δ,ite_eq_right h] using
        (show realAnalyticGermOfDot 0 (fun _ => (0:ℝ)) analyticAt_const = 0 from rfl)
  have hB : ∑ l : Fin m, B.repr (Pi.single k 1) l * B l j =
      (Pi.single k 1 : Fin m → RealAnalyticGermDot 0) j := by
    have h := congrArg (fun u : Fin m → RealAnalyticGermDot 0 => u j)
      (B.sum_repr (Pi.single k 1))
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
  have heq : realAnalyticGermOfDot 0 δ hδ =
      ∑ l : Fin m, realAnalyticGermOfDot 0 (oneParamBasisForwardDot B l k)
        (oneParamBasisForward_analytic_dot B l k) *
        realAnalyticGermOfDot 0 (oneParamBasisBackwardDot B j l)
          (oneParamBasisBackward_analytic_dot B j l) := by
    simpa only [hδGerm,oneParamBasisForward_germ_dot,oneParamBasisBackward_germ_dot] using hB.symm
  exact ((oneParamGerm_sumMul_iff_eventuallyEq_dot 0 δ hδ
    (fun l => oneParamBasisForwardDot B l k) (fun l => oneParamBasisBackwardDot B j l)
    (fun l => oneParamBasisForward_analytic_dot B l k)
    (fun l => oneParamBasisBackward_analytic_dot B j l)).mp heq).symm

theorem oneParamBasis_repr_eq_matrix_dot (v : Fin m → RealAnalyticGermDot 0) (k : Fin m) :
    B.repr v k = ∑ j : Fin m, B.repr (Pi.single j 1) k * v j := by
  classical
  have hv : (∑ j : Fin m, v j • Pi.single j 1) = v := by
    simpa only [Pi.basisFun_repr,Pi.basisFun_apply] using
      (Pi.basisFun (RealAnalyticGermDot 0) (Fin m)).sum_repr v
  calc
    _ = B.repr (∑ j : Fin m, v j • Pi.single j 1) k :=
      congrArg (fun u => B.repr u k) hv.symm
    _ = _ := by simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,mul_comm]

end BasisRealization

theorem oneParamBiv_coefficient_analytic_dot (f : ℝ → ℝ → ℝ)
    (hf : AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2) 0) (i : ℕ) :
    AnalyticAt ℝ (fun y => ordinaryTaylorCoeffDot (fun x => f x y) i) 0 := by
  obtain ⟨p,r,hp⟩ := hf
  obtain ⟨q,hq⟩ := paperBiv_xCoeff_powerSeries_y_sameRadius_dot f p r hp i
  exact hq.analyticAt

theorem oneParamBiv_slices_eventually_analytic_dot (f : ℝ → ℝ → ℝ)
    (hf : AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2) 0) :
    ∀ᶠ y in 𝓝 (0:ℝ), AnalyticAt ℝ (fun x => f x y) 0 := by
  have hy : Tendsto (fun y : ℝ => ((0,y):ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    paperBivAxisYDot.continuous.continuousAt.tendsto
  filter_upwards [hy.eventually hf.eventually_analyticAt] with y hyf
  have hline : AnalyticAt ℝ (fun x : ℝ => (x,y)) 0 := analyticAt_id.prod analyticAt_const
  exact hyf.comp (f := fun x : ℝ => (x,y)) (x := 0) hline

section JointTransform
variable {m : ℕ}
variable (B : Basis (Fin m) (RealAnalyticGermDot 0) (Fin m → RealAnalyticGermDot 0))
variable (f : ℝ → ℝ → Fin m → ℝ)
variable (hf : ∀ j, AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2 j) 0)

def oneParamBasisTransformDot (x y : ℝ) (k : Fin m) : ℝ :=
  ∑ j : Fin m, oneParamBasisForwardDot B k j y * f x y j

include hf
theorem oneParamBasisTransform_analytic_dot (k : Fin m) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => oneParamBasisTransformDot B f z.1 z.2 k) 0 := by
  unfold oneParamBasisTransformDot
  apply Finset.analyticAt_fun_sum
  intro j _
  have hF : AnalyticAt ℝ (fun z : ℝ × ℝ => oneParamBasisForwardDot B k j z.2) 0 :=
    (oneParamBasisForward_analytic_dot B k j).compContinuousLinearMap (u:=ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact hF.mul (hf j)

theorem oneParamBasisTransform_coefficient_eventual_dot (i : ℕ) (k : Fin m) :
    (fun y => ordinaryTaylorCoeffDot (fun x => oneParamBasisTransformDot B f x y k) i) =ᶠ[𝓝 0]
      fun y => ∑ j : Fin m, oneParamBasisForwardDot B k j y *
        ordinaryTaylorCoeffDot (fun x => f x y j) i := by
  have hslice : ∀ᶠ y in 𝓝 (0:ℝ), ∀ j : Fin m, AnalyticAt ℝ (fun x => f x y j) 0 :=
    Filter.eventually_all.mpr (fun j => oneParamBiv_slices_eventually_analytic_dot _ (hf j))
  filter_upwards [hslice] with y hy
  have hterm (j : Fin m) : ContDiffAt ℝ i
      (fun x => oneParamBasisForwardDot B k j y * f x y j) 0 := by
    have hc : ContDiffAt ℝ i (fun _ : ℝ => oneParamBasisForwardDot B k j y) 0 := contDiffAt_const
    exact hc.mul (hy j).contDiffAt
  unfold oneParamBasisTransformDot ordinaryTaylorCoeffDot
  rw [iteratedDeriv_fun_sum (fun j _ => hterm j),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedDeriv_const_mul_field]
  simp only [smul_eq_mul]
  ring

/-- The actual parameter germ of each transformed time coefficient is
precisely the Smith-basis coordinate of the original coefficient germ. -/
theorem oneParamBasisTransform_coefficient_germ_dot (i : ℕ) (k : Fin m) :
    realAnalyticGermOfDot 0 (fun y => ordinaryTaylorCoeffDot
      (fun x => oneParamBasisTransformDot B f x y k) i)
      (oneParamBiv_coefficient_analytic_dot _ (oneParamBasisTransform_analytic_dot B f hf k) i) =
    B.repr (fun j => realAnalyticGermOfDot 0 (fun y => ordinaryTaylorCoeffDot (fun x => f x y j) i)
      (oneParamBiv_coefficient_analytic_dot _ (hf j) i)) k := by
  classical
  rw [oneParamBasis_repr_eq_matrix_dot]
  have heq := (oneParamGerm_sumMul_iff_eventuallyEq_dot 0
    (fun y => ordinaryTaylorCoeffDot (fun x => oneParamBasisTransformDot B f x y k) i)
    (oneParamBiv_coefficient_analytic_dot _ (oneParamBasisTransform_analytic_dot B f hf k) i)
    (fun j => oneParamBasisForwardDot B k j)
    (fun j y => ordinaryTaylorCoeffDot (fun x => f x y j) i)
    (fun j => oneParamBasisForward_analytic_dot B k j)
    (fun j => oneParamBiv_coefficient_analytic_dot _ (hf j) i)).mpr
      (oneParamBasisTransform_coefficient_eventual_dot B f hf i k)
  simpa only [oneParamBasisForward_germ_dot] using heq

end JointTransform

#print axioms oneParamGermRep_analytic_dot
#print axioms oneParamGermRep_eq_dot
#print axioms oneParamGerm_sumMul_iff_eventuallyEq_dot
#print axioms oneParamBasisForward_germ_dot
#print axioms oneParamBasisBackward_germ_dot
#print axioms oneParamBasis_matrix_inverse_dot
#print axioms oneParamBasis_repr_eq_matrix_dot
#print axioms oneParamBiv_coefficient_analytic_dot
#print axioms oneParamBiv_slices_eventually_analytic_dot
#print axioms oneParamBasisTransform_analytic_dot
#print axioms oneParamBasisTransform_coefficient_eventual_dot
#print axioms oneParamBasisTransform_coefficient_germ_dot

end Wigner.Supplement51.Parametric
