module
public import StripProfileExcess
public import StripShapeWeight
public import StripPhaseReal

@[expose] public section

/-! Theorem 8.2 for arbitrary unbounded prescribed sets of dilations. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology
variable {s : ℝ}

theorem fourierGain {symm boundary : Prop} (hs : 0 < s) (hs' : s ≤ log 2 / 2)
    (P : StripProfile s symm boundary) (hP : P.Varies) : P.FourierGain := by
  obtain ⟨t,ht,hts,hm,h0,h1,h2⟩ := P.phase_heights hs hP
  exact fourierGain_of_heights hs hs' P ht hts hm h0 h1 h2

theorem prescribed_rate (symm boundary : Prop)
    (hs : 0 < s) (hs' : s ≤ log 2 / 2) (D : Set ℝ) (hD : ¬ BddAbove D) :
    {P : StripProfile s symm boundary | 0 < P.lowerRate hs D ∧
      P.lowerRate hs D < ((2 * (1 - exp (-2 * s)) : ℝ) : EReal)}
      ∈ residual (StripProfile s symm boundary) :=
  prescribed_rate_of_fourier_gain symm boundary hs hs' D hD (fourierGain hs hs')

#print axioms fourierGain
#print axioms prescribed_rate
end Wigner.Oval.StripProfile
