module
public import WignerOpposingSeparatedGPhaseCoreDot
public import WignerOpposingTubeBandCoefficientsDot

@[expose] public section

noncomputable section
namespace Wigner.Opposing.Tube
open Real

/-- The normalization in the high band removes z-independent radial
terms; these must be retained in g differentiation, and are legitimate
unit-modulus radial multipliers only after g integration by parts. -/
theorem separated_high_phase_split_dot {b R q z η X Y θ n g : ℝ}
    (hb : 0 < b) (hq : 0 < q) (hz : 0 < z)
    (hRad : 0 < 1+b*(q*z)^2+2*b*(q*z)*(η*g))
    (hp : (((1/q,η*g),z) : BandPoint) ∈ normalizedDomain b) :
    separatedRootPhaseDot b (q*z) R (R*q^2) η X Y θ n g =
      (R*q)*(z-highA b ((1/q,η*g),z)*X^2-highC b ((1/q,η*g),z)*Y^2+
        (q*η)*g*X*Y*Real.cos θ) -
      R*q^2*((1/(2*Real.sqrt b)-η*g/2)*X^2+
        (-1/(2*Real.sqrt b)-η*g/2)*Y^2)-n*θ := by
  let t := angularT b (q*z) (η*g)
  have ht : 0 < t := by unfold t angularT; positivity
  have hg : gamma b (q*z) t=η*g :=
    separated_gamma_angularT_dot hb.ne' (mul_ne_zero hq.ne' hz.ne') hRad.le
  have h := high_coefficients_exact hb hq hz ht
  dsimp only at h
  rw [hg] at h
  obtain ⟨ha,hc⟩ := h hp
  dsimp only [t] at ha hc
  rw [separatedRootPhase_coefficients_dot hb.ne' (mul_ne_zero hq.ne' hz.ne') hRad.le,
    ha,hc]
  ring


#print axioms separated_high_phase_split_dot

end Wigner.Opposing.Tube
