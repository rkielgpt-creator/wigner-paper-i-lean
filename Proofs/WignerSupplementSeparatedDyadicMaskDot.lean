module
public import WignerSupplementSeparatedWeightedBoxDot
public import WignerSupplementInputBandDyadicDot

@[expose] public section
/-! Uniform arbitrary finite mask assembly of the separated-band
dyadic pieces. Scalar axis Fourier cancellation is a separately
consumed statement from the Cauchy seat. No requirement that a
finite set of pairs form a rectangle. -/
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Wigner.SupplementPV

variable {E:Type*} [NormedAddCommGroup E]

def separatedDyadicScaleDot (r:ℝ) (j:ℕ) : ℝ:=r*(1/2:ℝ)^j

theorem separatedDyadicScale_nonneg_dot {r:ℝ} (hr:0≤r) (j:ℕ) :
    0≤separatedDyadicScaleDot r j := by unfold separatedDyadicScaleDot; positivity

theorem separatedDyadicScale_sum_dot {r:ℝ} (hr:0≤r) (s:Finset ℕ) :
    (∑ j∈s,separatedDyadicScaleDot r j)≤2*r := by
  simp only [separatedDyadicScaleDot,←Finset.mul_sum]
  have hs : (∑ j∈s,(1/2:ℝ)^j)≤2 := by
    calc
      _ ≤ ∑' j:ℕ,(1/2:ℝ)^j :=
        (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).sum_le_tsum
          s (fun _ _=>by positivity)
      _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)];norm_num
  calc
    _ ≤ r*2 := mul_le_mul_of_nonneg_left hs hr
    _ = _ := by ring

theorem separatedScaledMoment_sum_dot (μ:Measure ℝ) (a:ℕ→ℝ→ℂ) {r B:ℝ}
    (hr:0≤r) (hB:0≤B) (hb:∀ j,axisMomentDot μ (a j)≤B) (s:Finset ℕ) :
    (∑ j∈s,separatedDyadicScaleDot r j*axisMomentDot μ (a j))≤2*r*B := by
  calc
    _ ≤ ∑ j∈s,separatedDyadicScaleDot r j*B := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hb j) (separatedDyadicScale_nonneg_dot hr j)
    _ = (∑ j∈s,separatedDyadicScaleDot r j)*B := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (separatedDyadicScale_sum_dot hr s) hB

/-- Arithmetic assembly valid for every arbitrary collection of scale
pairs, consuming only actual nonnegative, uniformly summable moment
and scalar sequences. -/
theorem separatedFiniteMask_norm_dot (s:Finset (ℕ×ℕ)) (T:ℕ→ℕ→E)
    (D Mx My Sx Sy:ℝ) (X Y K L:ℕ→ℝ)
    (hD:0≤D) (hX:∀ j,0≤X j) (hY:∀ j,0≤Y j) (hK:∀ j,0≤K j) (hL:∀ j,0≤L j)
    (hMX:∀ t:Finset ℕ,(∑ j∈t,X j)≤Mx) (hMY:∀ t:Finset ℕ,(∑ j∈t,Y j)≤My)
    (hSX:∀ t:Finset ℕ,(∑ j∈t,K j)≤Sx) (hSY:∀ t:Finset ℕ,(∑ j∈t,L j)≤Sy)
    (hT:∀ j k,‖T j k‖≤D*(X j*Y k+X j*L k+K j*Y k)) :
    ‖∑ p∈s,T p.1 p.2‖≤D*(Mx*My+Mx*Sy+Sx*My) := by
  have hxy:=finite_mask_prod_le_dot s X Y Mx My hX hY hMX hMY
  have hxl:=finite_mask_prod_le_dot s X L Mx Sy hX hL hMX hSY
  have hky:=finite_mask_prod_le_dot s K Y Sx My hK hY hSX hMY
  calc
    _ ≤ ∑ p∈s,‖T p.1 p.2‖ := norm_sum_le _ _
    _ ≤ ∑ p∈s,D*(X p.1*Y p.2+X p.1*L p.2+K p.1*Y p.2) :=
      Finset.sum_le_sum (fun p _=>hT p.1 p.2)
    _ = D*((∑ p∈s,X p.1*Y p.2)+(∑ p∈s,X p.1*L p.2)+(∑ p∈s,K p.1*Y p.2)) := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hxy hxl) hky) hD

/-- Exact finite physical-box assembly from the actual box estimates.
The bound is uniform in the pair mask, and in modulation frequencies
provided the separately cancelling scalar-integral sums Sx,Sy are
uniform in those frequencies. The dyadic scale is r·2⁻ʲ. -/
theorem separatedDyadic_integrated_bound_dot (μ ν:Measure ℝ)
    (s:Finset (ℕ×ℕ)) (T:ℕ→ℕ→E) (a b:ℕ→ℝ→ℂ)
    (r Bx By Sx Sy D:ℝ) (hr:0≤r) (hBx:0≤Bx) (hBy:0≤By) (hD:0≤D)
    (hAx:∀ j,axisMomentDot μ (a j)≤Bx) (hAy:∀ j,axisMomentDot ν (b j)≤By)
    (hSx:∀ t:Finset ℕ,(∑ j∈t,axisScalarFactorDot μ (a j))≤Sx)
    (hSy:∀ t:Finset ℕ,(∑ j∈t,axisScalarFactorDot ν (b j))≤Sy)
    (hT:∀ j k,‖T j k‖≤
      D*separatedDyadicScaleDot r j*separatedDyadicScaleDot r k*
        axisMomentDot μ (a j)*axisMomentDot ν (b k)+
      D*separatedDyadicScaleDot r j*axisMomentDot μ (a j)*axisScalarFactorDot ν (b k)+
      D*separatedDyadicScaleDot r k*axisMomentDot ν (b k)*axisScalarFactorDot μ (a j)) :
    ‖∑ p∈s,T p.1 p.2‖≤
      D*((2*r*Bx)*(2*r*By)+(2*r*Bx)*Sy+Sx*(2*r*By)) := by
  let X:=fun j=>separatedDyadicScaleDot r j*axisMomentDot μ (a j)
  let Y:=fun j=>separatedDyadicScaleDot r j*axisMomentDot ν (b j)
  let K:=fun j=>axisScalarFactorDot μ (a j)
  let L:=fun k=>axisScalarFactorDot ν (b k)
  apply separatedFiniteMask_norm_dot s T D (2*r*Bx) (2*r*By) Sx Sy X Y K L hD
    (fun j=>mul_nonneg (separatedDyadicScale_nonneg_dot hr j) (axisMoment_nonneg_dot μ (a j)))
    (fun k=>mul_nonneg (separatedDyadicScale_nonneg_dot hr k) (axisMoment_nonneg_dot ν (b k)))
    (fun j=>axisScalarFactor_nonneg_dot μ (a j)) (fun k=>axisScalarFactor_nonneg_dot ν (b k))
    (separatedScaledMoment_sum_dot μ a hr hBx hAx) (separatedScaledMoment_sum_dot ν b hr hBy hAy)
    hSx hSy
  intro j k
  refine (hT j k).trans_eq ?_
  dsimp [X,Y,K,L]
  ring

#print axioms separatedDyadicScale_nonneg_dot
#print axioms separatedDyadicScale_sum_dot
#print axioms separatedScaledMoment_sum_dot
#print axioms separatedFiniteMask_norm_dot
#print axioms separatedDyadic_integrated_bound_dot
end Wigner.SupplementPV

