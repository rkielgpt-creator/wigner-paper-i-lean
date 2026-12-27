module
public import WignerOpposingTubeSphereMomentDot
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section


/-! Extend the exact four-space sphere/disk homogeneous moments to
every real polynomial of the projected coordinates. This is enough
for every zonal Chebyshev convolution kernel. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Metric Set MeasureTheory
open scoped BigOperators

def tubeCoord2 (z : ℂ) : Fin 2→ℝ := ![z.re,z.im]

def tubePolyEval2 (P : MvPolynomial (Fin 2) ℝ) (z : ℂ) : ℝ :=
  MvPolynomial.eval (tubeCoord2 z) P

theorem tubeCoord2_continuous : Continuous tubeCoord2 := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im

theorem tubePolyEval2_continuous (P : MvPolynomial (Fin 2) ℝ) :
    Continuous (tubePolyEval2 P) :=
  (MvPolynomial.continuous_eval P).comp tubeCoord2_continuous

theorem tubePolyEval2_monomial_homogeneous (d : Fin 2→₀ℕ) (a : ℝ) :
    ∀ (r : ℝ), 0<r → ∀ z : ℂ,
      tubePolyEval2 (MvPolynomial.monomial d a) (r • z)=
        r^(d 0+d 1)*tubePolyEval2 (MvPolynomial.monomial d a) z := by
  intro r _ z
  simp only [tubePolyEval2,MvPolynomial.eval_monomial]
  rw [Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two,Fin.prod_univ_two]
  simp [tubeCoord2,Complex.smul_re,Complex.smul_im,smul_eq_mul,mul_pow,pow_add] <;> ring

theorem tubePolyEval2_sphere_integrable (P : MvPolynomial (Fin 2) ℝ) :
    Integrable (fun x : sphere (0:TubeE4) 1=>tubePolyEval2 P (x:TubeE4).fst)
      (volume : Measure TubeE4).toSphere := by
  have hfst : Continuous (fun x:TubeE4=>x.fst) := WithLp.continuous_fst 2 ℂ ℂ
  have hsub : Continuous (fun x:sphere (0:TubeE4) 1=>(x:TubeE4)) := continuous_subtypeVal
  have hc : Continuous (fun x : sphere (0:TubeE4) 1 =>
        tubePolyEval2 P (x:TubeE4).fst) :=
    (tubePolyEval2_continuous P).comp (hfst.comp hsub)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem tubePolyEval2_disk_integrable (P : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (tubePolyEval2 P) (ball (0:ℂ) 1) :=
  ((tubePolyEval2_continuous P).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall

/-- Exact four-dimensional spherical angular marginal for all
polynomial functions of the first two Cartesian coordinates. -/
theorem sphere4_disk_polynomial (P : MvPolynomial (Fin 2) ℝ) :
    (∫ x : sphere (0:TubeE4) 1,tubePolyEval2 P (x:TubeE4).fst
      ∂(volume : Measure TubeE4).toSphere)=
      2*Real.pi*(∫ z in ball (0:ℂ) 1,tubePolyEval2 P z) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
    exact sphere4_disk_homogeneous (d 0+d 1) _ (tubePolyEval2_monomial_homogeneous d a)
  | add P Q hP hQ =>
    have he (z : ℂ) : tubePolyEval2 (P+Q) z=tubePolyEval2 P z+tubePolyEval2 Q z := by
      simp [tubePolyEval2,MvPolynomial.eval_add]
    simp_rw [he]
    rw [MeasureTheory.integral_add (tubePolyEval2_sphere_integrable P)
      (tubePolyEval2_sphere_integrable Q),
      MeasureTheory.integral_add (tubePolyEval2_disk_integrable P)
      (tubePolyEval2_disk_integrable Q),hP,hQ]
    ring

#print axioms tubePolyEval2_monomial_homogeneous
#print axioms sphere4_disk_polynomial

end Wigner.Opposing.Tube
