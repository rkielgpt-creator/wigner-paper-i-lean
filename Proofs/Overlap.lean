module
public import WignerPacket

@[expose] public section
namespace Flandrin
open Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section
theorem conj_hermitePacket (z : ℂ) (x : ℝ) : conj (hermitePacket z x) = hermitePacket (conj z) x := by
  have htwo : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  simp [hermitePacket,←Complex.exp_conj,htwo]
theorem packetTimes (z w : ℂ) (x : ℝ) : hermitePacket z x * conj (hermitePacket w x) =
    Complex.exp ((-1:ℂ)*(x:ℂ)^2+(2*(z+conj w))*x+(-z^2-(conj w)^2)) := by
  rw [conj_hermitePacket]
  unfold hermitePacket
  rw [←Complex.exp_add]
  congr 1
  ring
theorem packets_overlap_integrable (z w : ℂ) :
    Integrable (fun x => hermitePacket z x * conj (hermitePacket w x)) := by
  simp_rw [packetTimes]
  apply integrable_cexp_quadratic'
  norm_num
/-- Exact ordinary L² pairing on the generating family, independent from
the computation of Wigner's cross kernel. -/
theorem packets_overlap (z w : ℂ) :
    (∫ x, hermitePacket z x * conj (hermitePacket w x)) =
    ((Real.pi:ℂ)^(1/2:ℂ)) * Complex.exp (2*z*conj w) := by
  simp_rw [packetTimes]
  rw [integral_cexp_quadratic (by norm_num : (-1:ℂ).re<0)]
  simp only [neg_neg,div_one]
  congr 2
  ring
#print axioms packets_overlap
end
end Flandrin
