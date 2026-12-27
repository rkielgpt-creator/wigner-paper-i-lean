module
public import PaperOneTrapassoLongCotlar
public import PaperOneTrapassoCompactStoppingPartition

@[expose] public section

/-!
# Actual positive long finite-grid operator

The literal compact stopped family is grouped by its original
dyadic scales and summed over the actual dyadic separations.
Its represented sum kernel is an actual finite rectangular kernel,
hence integrable against both measurable L² test representatives.
The native stopping data discharge all hypotheses of the actual
two-product Cotlar estimate. No operator bound is postulated.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set Filter MeasureTheory ContinuousLinearMap
open scoped BigOperators ComplexConjugate

def longFiniteConstantDot : ℝ := 36/(1-longGeometricRatioDot)^2

theorem longFiniteConstant_nonneg_dot : 0≤longFiniteConstantDot := by
  unfold longFiniteConstantDot
  positivity

/-- Actual finite rectangle pairing for arbitrary measurable L²
representatives, not merely the canonical measurable representative
of a given Lp element. -/
theorem finiteKernel_pair_memLp_dot (D : FiniteRectKernelDot)
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun z : ℝ×ℝ=>conj (v z.1)*D.K z*u z.2) ((volume : Measure ℝ).prod volume) ∧
    schurPairDot volume volume D.K u v=inner ℂ (hv.toLp v) (finiteKernelOperatorDot D (hu.toLp u)) := by
  have hI := (schur_pair_bound_dot volume volume D.K u v D.measurable huM hvM
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)
    ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv)
    (mul_nonneg measureReal_nonneg D.Mnonneg) (mul_nonneg measureReal_nonneg D.Mnonneg)
    (fun x=>(finiteKernel_row_bound_dot D x).1) (fun y=>(finiteKernel_column_bound_dot D y).1)
    (fun x=>(finiteKernel_row_bound_dot D x).2) (fun y=>(finiteKernel_column_bound_dot D y).2)).1
  let U := kernelL2MeasurableRepDot (hu.toLp u)
  let V := kernelL2MeasurableRepDot (hv.toLp v)
  have hUM : Measurable U := kernelL2Rep_measurable_dot _
  have hVM : Measurable V := kernelL2Rep_measurable_dot _
  have hU : u=ᵐ[volume] U := hu.coeFn_toLp.symm.trans (kernelL2Rep_ae_dot _)
  have hV : v=ᵐ[volume] V := hv.coeFn_toLp.symm.trans (kernelL2Rep_ae_dot _)
  have hUV : ∀ᵐ z ∂(volume : Measure ℝ).prod volume,v z.1=V z.1 ∧ u z.2=U z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (p:=fun z : ℝ×ℝ=>v z.1=V z.1 ∧ u z.2=U z.2)
      ((measurableSet_eq_fun (hvM.comp measurable_fst) (hVM.comp measurable_fst)).inter
        (measurableSet_eq_fun (huM.comp measurable_snd) (hUM.comp measurable_snd)))).mpr
    filter_upwards [hV] with x hx
    filter_upwards [hU] with y hy
    exact ⟨hx,hy⟩
  refine ⟨hI,?_⟩
  rw [finiteKernelOperator_pair_dot]
  unfold schurPairDot
  apply integral_congr_ae
  filter_upwards [hUV] with z hz
  rw [hz.1,hz.2]

theorem finiteKernel_pair_operator_bound_dot (D : FiniteRectKernelDot)
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    {C : ℝ} (hC : ‖finiteKernelOperatorDot D‖≤C) :
    Integrable (fun z : ℝ×ℝ=>conj (v z.1)*D.K z*u z.2) ((volume : Measure ℝ).prod volume) ∧
    ‖schurPairDot volume volume D.K u v‖≤
      C*(Real.sqrt (∫ x,‖v x‖^2)*Real.sqrt (∫ y,‖u y‖^2)) := by
  have h := finiteKernel_pair_memLp_dot D u v huM hvM hu hv
  refine ⟨h.1,?_⟩
  rw [h.2,l2_energy_toLp_dot hu,l2_energy_toLp_dot hv]
  calc
    _ ≤ ‖hv.toLp v‖*‖finiteKernelOperatorDot D (hu.toLp u)‖ := norm_inner_le_norm _ _
    _ ≤ ‖hv.toLp v‖*(‖finiteKernelOperatorDot D‖*‖hu.toLp u‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖finiteKernelOperatorDot D‖*(‖hv.toLp v‖*‖hu.toLp u‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (mul_nonneg (norm_nonneg _) (norm_nonneg _))

def gridLongScaleDataDot (S : Finset (ℤ×ℤ)) (γ : ℝ→ℝ) (hγ : Continuous γ)
    (n : ℕ) (ε : ℝ) (k : ℤ) : FiniteRectKernelDot :=
  positiveLongScaleDataDot (gridFamilyAtScaleDot S k) γ hγ (gridFamilyStartDot k)
    (fun j=>gridFamilyStartDot k j+dyadicScaleDot k) (((2:ℝ)^n)*dyadicScaleDot k)
    ε (mul_pos (by positivity) (dyadicScale_pos_dot k))

def gridPositiveLongDataDot (S : Finset (ℤ×ℤ)) (J : Finset ℕ)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (ε : ℝ) : FiniteRectKernelDot :=
  finiteKernelSumDataDot J (fun n=>finiteKernelSumDataDot (gridFamilyScalesDot S)
    (gridLongScaleDataDot S γ hγ n ε))

theorem gridPositiveLongData_operator_dot (S : Finset (ℤ×ℤ)) (J : Finset ℕ)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (ε : ℝ) :
    finiteKernelOperatorDot (gridPositiveLongDataDot S J γ hγ ε)=
      ∑ n∈J,∑ k∈gridFamilyScalesDot S,
        positiveLongDyadicOperatorDot (gridFamilyAtScaleDot S) γ hγ gridFamilyStartDot
          ((2:ℝ)^n) ε (by positivity) k := by
  unfold gridPositiveLongDataDot
  rw [finiteKernelOperator_sum_dot]
  refine Finset.sum_congr rfl fun n _=>?_
  rw [finiteKernelOperator_sum_dot]
  rfl

/-- Actual double-scale sum of the literal positive kernels
on the original finite grid, with actual parent-bad nonuple mass. -/
theorem gridPositiveLongData_norm_dot (S : Finset (ℤ×ℤ)) (J : Finset ℕ)
    (γ γ' κ : ℝ→ℝ) (hGamma : Continuous γ) {ε : ℝ} (hε : 0<ε)
    (hγ : ∀ q,HasDerivAt γ (γ' q) q) (hγ' : ∀ q,HasDerivAt γ' (κ q) q)
    (hκ : Continuous κ) (hκ0 : ∀ q,0≤κ q)
    (hStop : ∀ p∈S,gridCellStoppedDot κ p.1 p.2)
    (hD : (↑S : Set (ℤ×ℤ)).PairwiseDisjoint (fun p=>gridCellDot p.1 p.2)) :
    ‖finiteKernelOperatorDot (gridPositiveLongDataDot S J γ hGamma ε)‖≤longFiniteConstantDot := by
  rw [gridPositiveLongData_operator_dot]
  unfold longFiniteConstantDot
  have hMass (k j : ℤ) (hj : j∈gridFamilyAtScaleDot S k) :=
    gridCell_stopped_mass_data_dot κ hκ hκ0 (hStop (k,j) ((gridFamilyAtScale_mem_dot S k j).mp hj))
  have hStop' (k j : ℤ) (hj : j∈gridFamilyAtScaleDot S k) :
      (dyadicScaleDot k)^2*(∫ q in cellTripleDot (gridFamilyStartDot k j)
        (gridFamilyStartDot k j+dyadicScaleDot k),κ q)≤1 := by
    unfold dyadicScaleDot
    rw [gridFamilyStart_right_dot]
    simpa only [gridFamilyStartDot,gridCell_length_dot] using (hMass k j hj).1
  have hBad (k j : ℤ) (hj : j∈gridFamilyAtScaleDot S k) :
      1<4*(dyadicScaleDot k)^2*(∫ q in cellNonupleDot (gridFamilyStartDot k j)
        (gridFamilyStartDot k j+dyadicScaleDot k),κ q) := by
    unfold dyadicScaleDot
    rw [gridFamilyStart_right_dot]
    simpa only [gridFamilyStartDot,gridCell_length_dot] using (hMass k j hj).2
  exact longDyadic_double_sum_norm_dot J (gridFamilyScalesDot S) (gridFamilyAtScaleDot S)
    γ γ' κ hGamma gridFamilyStartDot hε
    (fun k=>gridFamilyScale_disjoint_dot S hD k)
    (fun k l _ hi _ hj=>gridFamily_crossOrder_dot S hD k l hi hj)
    hγ hγ' hκ hκ0 hStop' hBad

/-- Positive and transposed-conjugate negative long terms
are absolutely integrable and both have the same uniform constant. -/
theorem gridLong_pair_bounds_dot (S : Finset (ℤ×ℤ)) (J : Finset ℕ)
    (γ γ' κ : ℝ→ℝ) (hGamma : Continuous γ) {ε : ℝ} (hε : 0<ε)
    (hγ : ∀ q,HasDerivAt γ (γ' q) q) (hγ' : ∀ q,HasDerivAt γ' (κ q) q)
    (hκ : Continuous κ) (hκ0 : ∀ q,0≤κ q)
    (hStop : ∀ p∈S,gridCellStoppedDot κ p.1 p.2)
    (hD : (↑S : Set (ℤ×ℤ)).PairwiseDisjoint (fun p=>gridCellDot p.1 p.2))
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    let D := gridPositiveLongDataDot S J γ hGamma ε
    let E := finiteKernelAdjointDataDot D
    let R := longFiniteConstantDot*(Real.sqrt (∫ x,‖v x‖^2)*Real.sqrt (∫ y,‖u y‖^2))
    (Integrable (fun z : ℝ×ℝ=>conj (v z.1)*D.K z*u z.2) ((volume : Measure ℝ).prod volume) ∧
      ‖schurPairDot volume volume D.K u v‖≤R) ∧
    (Integrable (fun z : ℝ×ℝ=>conj (v z.1)*E.K z*u z.2) ((volume : Measure ℝ).prod volume) ∧
      ‖schurPairDot volume volume E.K u v‖≤R) := by
  dsimp only
  let D := gridPositiveLongDataDot S J γ hGamma ε
  have h := gridPositiveLongData_norm_dot S J γ γ' κ hGamma hε hγ hγ' hκ hκ0 hStop hD
  have hAdj : ‖finiteKernelOperatorDot (finiteKernelAdjointDataDot D)‖≤longFiniteConstantDot := by
    rw [← finiteKernelOperator_adjoint_dot]
    exact (LinearIsometryEquiv.norm_map adjoint (finiteKernelOperatorDot D)).le.trans h
  exact ⟨finiteKernel_pair_operator_bound_dot D u v huM hvM hu hv h,
    finiteKernel_pair_operator_bound_dot (finiteKernelAdjointDataDot D) u v huM hvM hu hv hAdj⟩

#print axioms longFiniteConstant_nonneg_dot
#print axioms finiteKernel_pair_memLp_dot
#print axioms finiteKernel_pair_operator_bound_dot
#print axioms gridPositiveLongData_operator_dot
#print axioms gridPositiveLongData_norm_dot
#print axioms gridLong_pair_bounds_dot
end Wigner.PaperOneTrapasso
