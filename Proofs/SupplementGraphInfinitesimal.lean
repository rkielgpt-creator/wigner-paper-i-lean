module
public import SupplementGraphRegular

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
variable {P Q : Mat d} {x y : ℝ}

def single (P Q : Mat d) (y x : ℝ) := physical (mix P Q x y)

theorem single_calibrated (hp : P.IsSymm) (hq : Q.IsSymm) (h : good P Q y x) :
    Calibrated (mix P Q x y) (single P Q y x) :=
  physical_calibrated (mix_symm hp hq _ _) h

theorem single_packet_deriv (hp : P.IsSymm) (hq : Q.IsSymm) (h : good P Q y x)
    (z w : Params d) :
    HasDerivAt (fun t => matrixElement (single P Q y t) z w)
      (↑(deriv (amplitude P Q y) x) * element (mix P Q x y) z w +
        (amplitude P Q y x:ℂ) * (-I * pool (mix P Q x y) z w P)) x := by
  have ha := ((amplitude_diff hp hq h).differentiableAt (by decide)).hasDerivAt.ofReal_comp
  refine (ha.fun_mul (element_deriv P Q z w x y)).congr_of_eventuallyEq ?_
  filter_upwards [good_near h] with t ht
  exact ((single_calibrated hp hq ht).packet z w).symm

theorem weak_body (hd : 0 < d) (hp : P.IsSymm) (hq : Q.IsSymm) (h : good P Q y x)
    (z w : Params d) :
    HasDerivAt (fun t => ⟪packetLp w,single P Q y t (embed hd (xPacket z))⟫)
      ⟪packetLp w,I • single P Q y x (symbol hd (coeffG P Q x y) (xPacket z)) +
        (correction P Q y x:ℂ) • single P Q y x (embed hd (xPacket z))⟫ x := by
  have hu := single_calibrated hp hq h
  rw [embed_packet,inner_add_right,inner_smul_right,inner_smul_right,coeffG,hu.body_eval hd hp,
    ←matrixElement,←hu.packet]
  have hn : (factor (mix P Q x y):ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (factor_pos hu.symmetric h).ne'
  convert single_packet_deriv hp hq h z w using 1 <;> try rfl
  rw [correction,ofReal_add,ofReal_div]
  unfold amplitude
  field_simp
  ring_nf
  rw [I_sq]
  ring

#print axioms weak_body
end Flandrin.Graph
