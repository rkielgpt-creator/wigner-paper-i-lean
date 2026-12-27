module
public import SupplementGraphOsc

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

theorem trans_twice (L : Mat d) (s : Phase d) (z w : Params d) :
    Differentiable ℝ (translated L s z w) ∧
      HasDerivAt (deriv (translated L s z w))
        (-4 * pool L z w (quadPush L (Matrix.vecMulVec s s))) 0 := by
  let F (x : Phase d) := phaseFactor L x * wave z w x
  let G (x : Phase d) := omegaCoeff L s x * F x
  have hf : Integrable F := element_integrable L z w
  have he (x : Phase d) : omegaCoeff L s x * G x =
      -4 * ((qdot (quadPush L (Matrix.vecMulVec s s)) x x:ℂ) * F x) := by
    unfold G
    rw [←mul_assoc,coeff_sq,mul_assoc]
  have hi : Integrable (fun x => omegaCoeff L s x * G x) := by
    simp_rw [he]
    exact (qdot_moment L z w _).const_mul _
  have hg : Integrable G := by
    have hc : Continuous (omegaCoeff L s) := by unfold omegaCoeff shiftFreq dotProduct; fun_prop
    apply (hf.norm.add hi.norm).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    change ‖G x‖ ≤ ‖F x‖ + ‖omegaCoeff L s x * G x‖
    unfold G
    rw [norm_mul (omegaCoeff L s x),norm_mul (omegaCoeff L s x),norm_mul (omegaCoeff L s x)]
    have hb (a b : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ b) : a*b ≤ b+a*(a*b) := by
      nlinarith [mul_nonneg (sq_nonneg (a-1)) hh,mul_nonneg ha hh]
    exact hb _ _ (norm_nonneg _) (norm_nonneg _)
  refine ⟨fun t => (oscInt_deriv L s hf hg t).differentiableAt,?_⟩
  have hh : deriv (translated L s z w) = oscInt L s G :=
    funext fun t => (oscInt_deriv L s hf hg t).deriv
  rw [hh]
  have hd := oscInt_deriv L s hg hi 0
  have h₀ : oscInt L s (fun x => omegaCoeff L s x * G x) 0 =
      -4 * pool L z w (quadPush L (Matrix.vecMulVec s s)) := by
    simp only [oscInt,he,osc,ofReal_zero,zero_mul,Complex.exp_zero,one_mul,integral_const_mul]
    rfl
  rw [h₀] at hd
  exact hd

theorem translated_zero (L : Mat d) (s : Phase d) (z w : Params d) :
    translated L s z w 0 = element L z w := by
  simp [translated,osc,element]

theorem gaussian_scalar (a t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp (-I*((u:ℂ)^2*a)))
      ((-2*I*a*t) * Complex.exp (-I*((t:ℂ)^2*a))) t := by
  have h := ((((hasDerivAt_id' t).ofReal_comp.fun_pow 2).mul_const (a:ℂ)).const_mul (-I)).cexp
  convert h using 1
  simp only [ofReal_one,Nat.cast_ofNat]
  ring

#print axioms trans_twice
end Flandrin.Graph
