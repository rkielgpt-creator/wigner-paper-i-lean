module
public import SupplementGraphTranslated

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
variable {L : Mat d} {U : Lift d}

theorem prod_twice {f : ℝ → ℂ} (hf : Differentiable ℝ f) {b : ℂ}
    (h₂ : HasDerivAt (deriv f) b 0) (a : ℝ) (k : ℂ) :
    HasDerivAt (deriv (fun t : ℝ => k * (Complex.exp (-I*((t:ℂ)^2*a))*f t)))
      (k * ((-2*I*a) * f 0 + b)) 0 := by
  let g (t : ℝ) := Complex.exp (-I*((t:ℂ)^2*a))
  let j (t : ℝ) := -2*I*a*t
  have he : deriv (fun t => k * (g t*f t)) =
      fun t => k * ((j t*g t)*f t + g t*deriv f t) :=
    funext fun t => (((gaussian_scalar a t).fun_mul (hf t).hasDerivAt).const_mul _).deriv
  have hj : HasDerivAt j (-2*I*a) 0 := by
    simpa [j] using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul (-2*I*a))
  have hg : HasDerivAt g 0 0 := by simpa [g] using gaussian_scalar a 0
  have hh := ((((hj.fun_mul hg).fun_mul (hf 0).hasDerivAt).add (hg.fun_mul h₂)).const_mul k)
  change HasDerivAt (deriv (fun t => k * (g t*f t))) _ _
  rw [he]
  simpa [g,j] using hh

theorem Calibrated.second (h : Calibrated L U) (hd : 0 < d) (z w : Params d) (s : Phase d) :
    ⟪packetLp w,U (synth d (square hd s (xPacket z)))⟫ =
      (factor L:ℂ) * ((-2*I*qdot L s s)*element L z w +
        -4 * pool L z w (quadPush L (Matrix.vecMulVec s s))) := by
  let g := trail z (param s)
  let V := (innerSL ℂ (packetLp w)).comp U.toContinuousLinearEquiv.toContinuousLinearMap
  have hh : deriv (fun t => ⟪packetLp w,U (g t)⟫) = fun t => V (deriv g t) := by
    funext t
    exact ((V.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (((trail_smooth _ _).differentiable (by decide)) t).hasDerivAt).deriv
  have hp := (V.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (trail_twice hd z (param s))
  have hx := trans_twice L s z w
  have hy := prod_twice hx.1 hx.2 (qdot L s s) (factor L:ℂ)
  rw [translated_zero] at hy
  change HasDerivAt (fun t => V (deriv g t)) _ _ at hp
  rw [←hh] at hp
  simp only [g,h.translate] at hp
  exact hp.unique hy

#print axioms Calibrated.second
end Flandrin.Graph
