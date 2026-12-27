module
public import CarrierSchwartz

@[expose] public section

/-! Schwartz representatives of the normalized Gaussian packets of Lemma 3.4. -/
noncomputable section
namespace Wigner.NegativeCorrection
open MeasureTheory
open scoped SchwartzMap

/-- A Gaussian of width σ centered at x and modulated at frequency m. -/
def modPacket (σ x m : ℝ) : 𝓢(ℝ,ℂ) :=
  (centeredCarrier_schwartz σ x (σ^2*m)).choose

theorem modPacket_toLp (σ x m : ℝ) :
    (modPacket σ x m).toLp 2 (volume : Measure ℝ) = centeredCarrier σ x (σ^2*m) :=
  (centeredCarrier_schwartz σ x (σ^2*m)).choose_spec

#print axioms modPacket
#print axioms modPacket_toLp
end Wigner.NegativeCorrection
