module
public import SupplementGraphChartStrong

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix Matrix.Norms.Operator
open Set

theorem chart_path (hd : 0 < d) {S : Mat d} {A : ℝ → Mat d} {t : ℝ}
    (hs : S ∈ Matrix.symplecticGroup (Fin d) ℝ) (h₀ : A 0 = 1)
    (ha : ∀ u ∈ uIcc (0:ℝ) t, ∀ᶠ v in 𝓝 u, A v ∈ Matrix.symplecticGroup (Fin d) ℝ)
    (hc : ∀ u ∈ uIcc (0:ℝ) t, DifferentiableAt ℝ A u)
    (hi : ∀ u ∈ uIcc (0:ℝ) t, IsUnit (A u + 1).det ∧ IsUnit (S * A u + 1).det) :
    chartLift (S * A t) = (chartLift (A t)).trans (chartLift S) := by
  classical
  let B (u : ℝ) := if A u ∈ Matrix.symplecticGroup (Fin d) ℝ then A u else 1
  have hb (u : ℝ) : B u ∈ Matrix.symplecticGroup (Fin d) ℝ := by
    unfold B
    split
    · assumption
    · exact one_mem _
  have he (v : FockH d) : chartLift (S * A t)
      ((chartLift (A t)).symm (embed hd v)) = chartLift S (embed hd v) := by
    let f (s : ℝ) := chartLift (S * A s) ((chartLift (A s)).symm (embed hd v))
    have hv (u : ℝ) (hu : u ∈ uIcc (0:ℝ) t) : HasDerivAt f 0 u := by
      have hz : B =ᶠ[𝓝 u] A := (ha u hu).mono fun w hw => ite_eq_left hw
      let X := (B u)⁻¹ * deriv A u
      have hD : HasDerivAt B (B u * X) u := by
        unfold X
        rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (SymplecticGroup.symplectic_det (hb u)),
          Matrix.one_mul]
        exact (hc u hu).hasDerivAt.congr_of_eventuallyEq hz
      have hD' : HasDerivAt (fun w => S * B w) (S * B u * X) u := by
        rw [Matrix.mul_assoc]
        exact hD.const_mul _
      have hn := hi u hu
      rw [← hz.eq_of_nhds] at hn
      apply (quotient_velocity
        (chart_velocity hd hD' (fun w => mul_mem hs (hb w)) hn.2)
        (chart_velocity hd hD hb hn.1) v).congr_of_eventuallyEq
      filter_upwards [hz] with w hw
      simp only [f,hw]
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := fun _ => 0) hv (intervalIntegrable_const)
    have he' : f t = f 0 := sub_eq_zero.mp (by simpa using hh.symm)
    simpa [f,h₀,chart_one] using! he'
  have hm : ∀ u, chartLift (S * A t) ((chartLift (A t)).symm u) = chartLift S u := by
    intro u
    exact congrFun ((embed_dense_range hd).equalizer
      ((chartLift (S * A t)).continuous.comp (chartLift (A t)).symm.continuous)
      (chartLift S).continuous (funext he)) u
  apply LinearIsometryEquiv.ext
  intro u
  have hh := hm (chartLift (A t) u)
  rw [LinearIsometryEquiv.symm_apply_apply] at hh
  exact hh

#print axioms chart_path
end Flandrin.Graph
