module
public import StripProfileRate

@[expose] public section

/-! Complex phase for the Fourier gain argument in Section 8.2. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real
variable {s : ℝ} {symm boundary : Prop}

def gainPhase (P : StripProfile s symm boundary) (z : ℂ) : ℂ :=
  let u := P.F z / (P.minRadius:ℂ)
  1-u^2+(↑(2*exp (-2*s)):ℂ)*Complex.log u

#print axioms gainPhase
end Wigner.Oval.StripProfile
