module
public import PaperOneTrapassoLongPairBound
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Literal positive-long cell product-kernel integral

The actual signed positive-separation kernels V_I(x,y) and
conjugated V_J(z,y) multiply to the exact phase/amplitude, with the
correct 1/(4π²) factor and true interaction domain Y. This module
ties the scalar pair estimate to the literal product integral. No
abstract bounded-operator composition or Schur sum is asserted.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped ComplexConjugate
attribute [local instance] Classical.propDecidable

def positiveLongCellKernelDot (γ : ℝ→ℝ) (a b R ε x y : ℝ) : ℂ :=
  if (x+y)/2∈Ico a b ∧ x-y∈Ico R (2*R) ∧ ε<x-y then
    Complex.exp (((2*Real.pi*((x-y)*γ ((x+y)/2)):ℝ):ℂ)*Complex.I)/
      (2*(Real.pi:ℂ)*Complex.I*((x-y:ℝ):ℂ))
  else 0

/-- The exact integration domain is measurable. -/
theorem pairLongDomain_measurable_dot (a b c d R r ε x z : ℝ) :
    MeasurableSet (pairLongDomainDot a b c d R r ε x z) := by
  have hm : Measurable (fun y : ℝ => (x+y)/2) := by fun_prop
  have hn : Measurable (fun y : ℝ => (z+y)/2) := by fun_prop
  have hxy : Measurable (fun y : ℝ => x-y) := by fun_prop
  have hzy : Measurable (fun y : ℝ => z-y) := by fun_prop
  change MeasurableSet ((fun y : ℝ => (x+y)/2) ⁻¹' Ico a b ∩
    ((fun y : ℝ => (z+y)/2) ⁻¹' Ico c d ∩
     ((fun y : ℝ => x-y) ⁻¹' Ico R (2*R) ∩
      ((fun y : ℝ => z-y) ⁻¹' Ico r (2*r) ∩
       ({y : ℝ | ε<x-y} ∩ {y : ℝ | ε<z-y})))))
  exact (measurableSet_Ico.preimage hm).inter
    ((measurableSet_Ico.preimage hn).inter
      ((measurableSet_Ico.preimage hxy).inter
        ((measurableSet_Ico.preimage hzy).inter
          ((measurableSet_lt measurable_const hxy).inter
            (measurableSet_lt measurable_const hzy)))))

/-- Exact pointwise product of the two literal kernels, including
the adjoint's complex conjugation and signs. -/
theorem positiveLongCell_product_integrand_dot (γ : ℝ→ℝ)
    (a b c d R r ε x z y : ℝ) (hε : 0<ε) :
    positiveLongCellKernelDot γ a b R ε x y*conj (positiveLongCellKernelDot γ c d r ε z y) =
      (pairLongDomainDot a b c d R r ε x z).indicator
        (fun y => ((1/(4*Real.pi^2):ℝ):ℂ)*
          (proxyPhaseDot (2*Real.pi) (pairOscPhaseDot γ x z) y*(pairLongAmplitudeDot x z y:ℂ))) y := by
  unfold positiveLongCellKernelDot
  by_cases hI : (x+y)/2∈Ico a b ∧ x-y∈Ico R (2*R) ∧ ε<x-y
  · rw [ite_eq_left hI]
    by_cases hJ : (z+y)/2∈Ico c d ∧ z-y∈Ico r (2*r) ∧ ε<z-y
    · rw [ite_eq_left hJ]
      have hY : y∈pairLongDomainDot a b c d R r ε x z :=
        ⟨hI.1,hJ.1,hI.2.1,hJ.2.1,hI.2.2,hJ.2.2⟩
      rw [Set.indicator_of_mem hY]
      let A : ℂ := ((2*Real.pi*((x-y)*γ ((x+y)/2)):ℝ):ℂ)*Complex.I
      let B : ℂ := ((2*Real.pi*((z-y)*γ ((z+y)/2)):ℝ):ℂ)*Complex.I
      let Dx : ℂ := 2*(Real.pi:ℂ)*Complex.I*((x-y:ℝ):ℂ)
      let Dz : ℂ := 2*(Real.pi:ℂ)*Complex.I*((z-y:ℝ):ℂ)
      have hB : conj B = -B := by
        dsimp [B]
        simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
        ring
      have hDz : conj Dz = -Dz := by
        dsimp [Dz]
        simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
        ring
      change Complex.exp A / Dx * conj (Complex.exp B / Dz)=_
      rw [map_div₀,← Complex.exp_conj,hB,hDz,div_mul_div_comm,← Complex.exp_add]
      have hExp : A + -B = ((2*Real.pi*pairOscPhaseDot γ x z y:ℝ):ℂ)*Complex.I := by
        dsimp [A,B,pairOscPhaseDot]
        push_cast
        ring
      have hDen : Dx*(-Dz)=((4*Real.pi^2*((x-y)*(z-y)):ℝ):ℂ) := by
        dsimp [Dx,Dz]
        push_cast
        calc
          _ = -(4*(Real.pi:ℂ)^2*((x:ℂ)-(y:ℂ))*((z:ℂ)-(y:ℂ)))*Complex.I^2 := by ring
          _ = _ := by rw [Complex.I_sq]; ring
      rw [hExp,hDen]
      unfold proxyPhaseDot pairLongAmplitudeDot
      have hx : x-y≠0 := (hε.trans hI.2.2).ne'
      have hz : z-y≠0 := (hε.trans hJ.2.2).ne'
      have hxC : (x:ℂ)-(y:ℂ)≠0 := by exact_mod_cast hx
      have hzC : (z:ℂ)-(y:ℂ)≠0 := by exact_mod_cast hz
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,hxC,hzC]
    · rw [ite_eq_right hJ,map_zero,mul_zero]
      have hnY : y∉pairLongDomainDot a b c d R r ε x z :=
        fun hy => hJ ⟨hy.2.1,hy.2.2.2.1,hy.2.2.2.2.2⟩
      rw [Set.indicator_of_notMem hnY]
  · rw [ite_eq_right hI,zero_mul]
    have hnY : y∉pairLongDomainDot a b c d R r ε x z :=
      fun hy => hI ⟨hy.1,hy.2.2.1,hy.2.2.2.2.1⟩
    rw [Set.indicator_of_notMem hnY]

/-- The actual scalar composition kernel integral equals the
literal phase/amplitude expression of Lemma 4.7. -/
theorem pairLongKernel_eq_product_integral_dot (γ : ℝ→ℝ)
    (a b c d N ε x z : ℝ) (hε : 0<ε) :
    (∫ y,positiveLongCellKernelDot γ a b (N*(b-a)) ε x y*
      conj (positiveLongCellKernelDot γ c d (N*(d-c)) ε z y)) =
    pairLongKernelDot γ a b c d N ε x z := by
  let R := N*(b-a)
  let r := N*(d-c)
  let Y := pairLongDomainDot a b c d R r ε x z
  let g : ℝ→ℂ := fun y => proxyPhaseDot (2*Real.pi) (pairOscPhaseDot γ x z) y*
    (pairLongAmplitudeDot x z y:ℂ)
  have hY : MeasurableSet Y := pairLongDomain_measurable_dot a b c d R r ε x z
  calc
    _ = ∫ y,Y.indicator (fun y => ((1/(4*Real.pi^2):ℝ):ℂ)*g y) y := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y =>
        positiveLongCell_product_integrand_dot γ a b c d R r ε x z y hε
    _ = ∫ y in Y,((1/(4*Real.pi^2):ℝ):ℂ)*g y := integral_indicator hY
    _ = _ := integral_const_mul _ _

/-- Actual product integral version of the proved scalar pair bound,
with the same explicit factor in the gap. -/
theorem positiveLongCell_product_bound_dot (γ γ' κ : ℝ→ℝ)
    {a b c d N ε x z : ℝ} (hab : a<b) (hcd : c<d) (hts : d-c≤b-a) (hN : 1≤N)
    (hε : 0<ε) (hOrder : b≤c ∨ d≤a ∨ (a=c ∧ b=d))
    (hγ : ∀ t,HasDerivAt γ (γ' t) t) (hγ' : ∀ t,HasDerivAt γ' (κ t) t)
    (hκ : Continuous κ) (hκ0 : ∀ t,0≤κ t)
    (hStopI : (b-a)^2*(∫ t in cellTripleDot a b,κ t)≤1)
    (hStopJ : (d-c)^2*(∫ t in cellTripleDot c d,κ t)≤1) :
    ‖∫ y,positiveLongCellKernelDot γ a b (N*(b-a)) ε x y*
      conj (positiveLongCellKernelDot γ c d (N*(d-c)) ε z y)‖ ≤
      18/(N^2*(b-a)*(1+(d-c)^2*gapMassDot (pairLongGapDot a b c d) κ)) := by
  rw [pairLongKernel_eq_product_integral_dot γ a b c d N ε x z hε]
  exact pairLong_kernel_bound_dot γ γ' κ hab hcd hts hN hOrder hγ hγ' hκ hκ0 hStopI hStopJ

#print axioms pairLongDomain_measurable_dot
#print axioms positiveLongCell_product_integrand_dot
#print axioms pairLongKernel_eq_product_integral_dot
#print axioms positiveLongCell_product_bound_dot
end Wigner.PaperOneTrapasso
