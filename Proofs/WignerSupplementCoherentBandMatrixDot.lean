module
public import WignerSupplementCoherentWeightedHSDot
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
/-! Supplement (5.4): finite physical oscillator-band projections,
actual matrix-entry Hilbert--Schmidt norm estimate, and the exact
energy-weight removal. Works for an arbitrary finite matrix of
physical form entries (including derivatives once their weighted HS
bound is supplied), not an assumed globally bounded derivative. -/
open Complex MeasureTheory Finset Set
open scoped BigOperators ComplexConjugate ComplexInnerProductSpace

noncomputable section
namespace Wigner.SupplementPV
open Flandrin

theorem physicalHermite_orthonormal_dot (d:ℕ) :
    Orthonormal ℂ (@physicalHermite d) := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  rw [←(bargmann d).inner_map_map,bargmann_hermite,bargmann_hermite,lp.inner_single_left]
  by_cases h:k=l
  · subst l; simp
  · simp [h,lp.single_apply_ne _ _ _ h]

def physicalBandProjectionDot {d:ℕ} (S:Finset (Fin d→ℕ)) :
    PhysicalH d→L[ℂ]PhysicalH d :=
  ∑ i∈S,InnerProductSpace.rankOne ℂ (physicalHermite i) (physicalHermite i)

theorem physicalBandProjection_apply_dot {d:ℕ} (S:Finset (Fin d→ℕ)) (v:PhysicalH d) :
    physicalBandProjectionDot S v=∑ i∈S,⟪physicalHermite i,v⟫ • physicalHermite i := by
  simp [physicalBandProjectionDot,InnerProductSpace.rankOne_apply]

def finiteBandRowDot {d:ℕ} (A:CoherentModePairDot d→ℂ) (S:Finset (Fin d→ℕ))
    (j:Fin d→ℕ) : PhysicalH d→L[ℂ]ℂ :=
  ∑ i∈S,A (i,j) • innerSL ℂ (physicalHermite i)

def finiteBandMatrixOperatorDot {d:ℕ} (A:CoherentModePairDot d→ℂ)
    (S T:Finset (Fin d→ℕ)) : PhysicalH d→L[ℂ]PhysicalH d :=
  ∑ j∈T,(finiteBandRowDot A S j).smulRight (physicalHermite j)

theorem finiteBandRow_apply_dot {d:ℕ} (A:CoherentModePairDot d→ℂ) (S:Finset (Fin d→ℕ))
    (j:Fin d→ℕ) (v:PhysicalH d) :
    finiteBandRowDot A S j v=∑ i∈S,A (i,j)*⟪physicalHermite i,v⟫ := by
  simp [finiteBandRowDot,innerSL_apply_apply,smul_eq_mul]

theorem finiteBandMatrixOperator_apply_dot {d:ℕ} (A:CoherentModePairDot d→ℂ)
    (S T:Finset (Fin d→ℕ)) (v:PhysicalH d) :
    finiteBandMatrixOperatorDot A S T v =
      ∑ j∈T,(∑ i∈S,A (i,j)*⟪physicalHermite i,v⟫) • physicalHermite j := by
  simp [finiteBandMatrixOperatorDot,
    ContinuousLinearMap.smulRight_apply,finiteBandRow_apply_dot]

theorem finiteBandMatrixOperator_actual_dot {d:ℕ} (U:PhysicalH d→L[ℂ]PhysicalH d)
    (S T:Finset (Fin d→ℕ)) :
    finiteBandMatrixOperatorDot (coherentPhysicalEntryDot U) S T =
      (physicalBandProjectionDot T).comp (U.comp (physicalBandProjectionDot S)) := by
  apply ContinuousLinearMap.ext; intro v
  rw [finiteBandMatrixOperator_apply_dot,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,physicalBandProjection_apply_dot,
    physicalBandProjection_apply_dot]
  simp only [map_sum,map_smul,inner_sum,inner_smul_right,coherentPhysicalEntryDot]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem physicalHermite_sum_normSq_dot {d:ℕ} (S:Finset (Fin d→ℕ))
    (c:(Fin d→ℕ)→ℂ) :
    ‖∑ i∈S,c i • physicalHermite i‖^2 = ∑ i∈S,‖c i‖^2 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, (physicalHermite_orthonormal_dot d).inner_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_conj,Complex.sq_norm,mul_comm]

theorem finite_complex_cauchy_dot {ι:Type*} (S:Finset ι) (f g:ι→ℂ) :
    ‖∑ i∈S,f i*g i‖^2 ≤ (∑ i∈S,‖f i‖^2)*(∑ i∈S,‖g i‖^2) := by
  have h := norm_sum_le S (fun i=>f i*g i)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq S (fun i=>‖f i‖) (fun i=>‖g i‖))

theorem finiteBandMatrixOperator_normSq_dot {d:ℕ} (A:CoherentModePairDot d→ℂ)
    (S T:Finset (Fin d→ℕ)) (v:PhysicalH d) :
    ‖finiteBandMatrixOperatorDot A S T v‖^2 ≤
      (∑ k∈S.product T,‖A k‖^2)*‖v‖^2 := by
  rw [finiteBandMatrixOperator_apply_dot,physicalHermite_sum_normSq_dot]
  have hB := (physicalHermite_orthonormal_dot d).sum_inner_products_le (s:=S) v
  calc
    _ ≤ ∑ j∈T,(∑ i∈S,‖A (i,j)‖^2)*‖v‖^2 := by
      apply Finset.sum_le_sum
      intro j _
      exact (finite_complex_cauchy_dot S (fun i=>A (i,j)) (fun i=>⟪physicalHermite i,v⟫)).trans
        (mul_le_mul_of_nonneg_left hB (by positivity))
    _ = (∑ j∈T,∑ i∈S,‖A (i,j)‖^2)*‖v‖^2 := by rw [Finset.sum_mul]
    _ = _ := by change _ = (∑ k ∈ S ×ˢ T, ‖A k‖^2)*‖v‖^2; rw [Finset.sum_product, Finset.sum_comm]

/-- Finite Hilbert--Schmidt to operator norm (actual orthonormal
Hermite basis elements; no entire-space Hilbert--Schmidt assumption). -/
theorem finiteBandMatrixOperator_norm_le_dot {d:ℕ} (A:CoherentModePairDot d→ℂ)
    (S T:Finset (Fin d→ℕ)) {B:ℝ} (hB:0≤B)
    (hHS:∑ k∈S.product T,‖A k‖^2≤B^2) :
    ‖finiteBandMatrixOperatorDot A S T‖≤B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  have h := (finiteBandMatrixOperator_normSq_dot A S T v).trans
    (mul_le_mul_of_nonneg_right hHS (sq_nonneg ‖v‖))
  exact le_of_sq_le_sq (by simpa [mul_pow] using h) (mul_nonneg hB (norm_nonneg _))

def outputWeightMatrixDot {d:ℕ} (a:ℝ) (A:CoherentModePairDot d→ℂ)
    (k:CoherentModePairDot d) : ℂ :=
  (Real.exp (a*coherentEnergyDot k.2-2*a*coherentEnergyDot k.1):ℂ)*A k

def inputWeightMatrixDot {d:ℕ} (a:ℝ) (A:CoherentModePairDot d→ℂ)
    (k:CoherentModePairDot d) : ℂ :=
  (Real.exp (a*coherentEnergyDot k.1-2*a*coherentEnergyDot k.2):ℂ)*A k

def inEnergyBandDot {d:ℕ} (N:ℝ) (k:Fin d→ℕ) : Prop :=
  N≤coherentEnergyDot k ∧ coherentEnergyDot k<2*N

theorem outputWeight_remove_entry_dot {d:ℕ} {a:ℝ} (ha:0≤a)
    {M N:ℝ} (A:CoherentModePairDot d→ℂ) (k:CoherentModePairDot d)
    (hin:inEnergyBandDot N k.1) (hout:inEnergyBandDot M k.2) :
    ‖A k‖^2 ≤ Real.exp (-2*a*M+8*a*N)*‖outputWeightMatrixDot a A k‖^2 := by
  rw [outputWeightMatrixDot,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _),mul_pow,pow_two (Real.exp _),←Real.exp_add,←mul_assoc,←Real.exp_add]
  have he : 0≤(-2*a*M+8*a*N)+
      ((a*coherentEnergyDot k.2-2*a*coherentEnergyDot k.1)+
      (a*coherentEnergyDot k.2-2*a*coherentEnergyDot k.1)) := by
    nlinarith [mul_le_mul_of_nonneg_left hout.1 ha,
      mul_le_mul_of_nonneg_left hin.2.le ha]
  simpa using mul_le_mul_of_nonneg_right
    (Real.one_le_exp_iff.mpr he) (sq_nonneg ‖A k‖)

theorem inputWeight_remove_entry_dot {d:ℕ} {a:ℝ} (ha:0≤a)
    {M N:ℝ} (A:CoherentModePairDot d→ℂ) (k:CoherentModePairDot d)
    (hin:inEnergyBandDot N k.1) (hout:inEnergyBandDot M k.2) :
    ‖A k‖^2 ≤ Real.exp (-2*a*N+8*a*M)*‖inputWeightMatrixDot a A k‖^2 := by
  rw [inputWeightMatrixDot,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _),mul_pow,pow_two (Real.exp _),←Real.exp_add,←mul_assoc,←Real.exp_add]
  have he : 0≤(-2*a*N+8*a*M)+
      ((a*coherentEnergyDot k.1-2*a*coherentEnergyDot k.2)+
      (a*coherentEnergyDot k.1-2*a*coherentEnergyDot k.2)) := by
    nlinarith [mul_le_mul_of_nonneg_left hin.1 ha,
      mul_le_mul_of_nonneg_left hout.2.le ha]
  simpa using mul_le_mul_of_nonneg_right
    (Real.one_le_exp_iff.mpr he) (sq_nonneg ‖A k‖)

theorem outputSeparatedBand_from_HS_dot {d:ℕ} {a C M N:ℝ} (ha:0≤a) (hC:0≤C)
    (A:CoherentModePairDot d→ℂ) (S T:Finset (Fin d→ℕ))
    (hS:∀ i∈S,inEnergyBandDot N i) (hT:∀ j∈T,inEnergyBandDot M j)
    (hM:8*N≤M)
    (hHS:∑ k∈S.product T,‖outputWeightMatrixDot a A k‖^2≤C^2) :
    ‖finiteBandMatrixOperatorDot A S T‖≤C*Real.exp (-a*M/2) := by
  apply finiteBandMatrixOperator_norm_le_dot A S T (by positivity)
  calc
    _ ≤ ∑ k∈S.product T,Real.exp (-2*a*M+8*a*N)*‖outputWeightMatrixDot a A k‖^2 :=
      Finset.sum_le_sum fun k hk=>outputWeight_remove_entry_dot ha A k
        (hS _ (Finset.mem_product.mp hk).1) (hT _ (Finset.mem_product.mp hk).2)
    _ = Real.exp (-2*a*M+8*a*N)*(∑ k∈S.product T,‖outputWeightMatrixDot a A k‖^2) := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp (-2*a*M+8*a*N)*C^2 :=
      mul_le_mul_of_nonneg_left hHS (Real.exp_nonneg _)
    _ ≤ Real.exp (-a*M)*C^2 := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hM ha])) (sq_nonneg _)
    _ = _ := by rw [mul_pow,pow_two (Real.exp _),←Real.exp_add,mul_comm]; congr 2; ring

theorem inputSeparatedBand_from_HS_dot {d:ℕ} {a C M N:ℝ} (ha:0≤a) (hC:0≤C)
    (A:CoherentModePairDot d→ℂ) (S T:Finset (Fin d→ℕ))
    (hS:∀ i∈S,inEnergyBandDot N i) (hT:∀ j∈T,inEnergyBandDot M j)
    (hN:8*M≤N)
    (hHS:∑ k∈S.product T,‖inputWeightMatrixDot a A k‖^2≤C^2) :
    ‖finiteBandMatrixOperatorDot A S T‖≤C*Real.exp (-a*N/2) := by
  apply finiteBandMatrixOperator_norm_le_dot A S T (by positivity)
  calc
    _ ≤ ∑ k∈S.product T,Real.exp (-2*a*N+8*a*M)*‖inputWeightMatrixDot a A k‖^2 :=
      Finset.sum_le_sum fun k hk=>inputWeight_remove_entry_dot ha A k
        (hS _ (Finset.mem_product.mp hk).1) (hT _ (Finset.mem_product.mp hk).2)
    _ = Real.exp (-2*a*N+8*a*M)*(∑ k∈S.product T,‖inputWeightMatrixDot a A k‖^2) := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp (-2*a*N+8*a*M)*C^2 :=
      mul_le_mul_of_nonneg_left hHS (Real.exp_nonneg _)
    _ ≤ Real.exp (-a*N)*C^2 := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hN ha])) (sq_nonneg _)
    _ = _ := by rw [mul_pow,pow_two (Real.exp _),←Real.exp_add,mul_comm]; congr 2; ring

open Classical in
/-- Literal finite mode set for energy interval [N,2N). Every index
satisfying the interval occurs in this finite set. -/
def energyBandModesDot (d N:ℕ) : Finset (Fin d→ℕ) :=
  (((Finset.univ : Finset (Fin d→Fin (2*N+1))).image
    (fun k i=>(k i).val)).filter (inEnergyBandDot (N:ℝ)))

theorem energyBandModes_mem_iff_dot (d N:ℕ) (k:Fin d→ℕ) :
    k∈energyBandModesDot d N ↔ inEnergyBandDot (N:ℝ) k := by
  classical
  unfold energyBandModesDot
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro hk
    refine ⟨?_,hk⟩
    apply Finset.mem_image.mpr
    have hdeg : (coherentEnergyDegreeDot k:ℝ)<N := by
      have h := hk.2
      unfold coherentEnergyDot at h
      linarith
    have hb (i:Fin d) : k i<2*N+1 := by
      have hki : k i≤coherentEnergyDegreeDot k :=
        Finset.single_le_sum (fun j _=>Nat.zero_le (k j)) (Finset.mem_univ i)
      have hki' : (k i:ℝ)<N := (show (k i:ℝ) ≤ (coherentEnergyDegreeDot k:ℝ) by exact_mod_cast hki).trans_lt hdeg
      exact_mod_cast (show (k i:ℝ)<2*N+1 by linarith)
    exact ⟨fun i=>⟨k i,hb i⟩,Finset.mem_univ _,rfl⟩

#print axioms physicalHermite_orthonormal_dot
#print axioms finiteBandMatrixOperator_actual_dot
#print axioms finiteBandMatrixOperator_norm_le_dot
#print axioms outputSeparatedBand_from_HS_dot
#print axioms inputSeparatedBand_from_HS_dot
#print axioms energyBandModes_mem_iff_dot

end Wigner.SupplementPV
