module
public import SupplementGraphWeyl

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

theorem length_nonneg (x : Phase d) : 0 ≤ lengthSq x :=
  Finset.sum_nonneg (f := fun i => x i*x i) (s := Finset.univ) fun _ _ => mul_self_nonneg _

theorem length_coord (x : Phase d) (i : JIx d) : (x i)^2 ≤ lengthSq x := by
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j*x j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem wave_moment (z w : Params d) :
    Integrable (fun x => lengthSq x * ‖wave z w x‖) := by
  let K := ‖carrier d‖ * Real.exp (3 * (lengthSq (unparam z)+lengthSq (unparam w)))
  have hm : Continuous (wave z w) := by unfold wave packetExp; fun_prop
  have hs : Continuous (@lengthSq d) := by unfold lengthSq dotProduct; fun_prop
  apply ((exp_length (d := d) (by norm_num : (0:ℝ)<1/4)).const_mul (4*K)).mono'
    (hs.mul hm.norm).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  have hx := length_nonneg x
  have hk : 0 ≤ K := by unfold K; positivity
  have h := wave_bound (unparam z) (unparam w) x
  rw [param_unparam,param_unparam] at h
  have hb : lengthSq x ≤ 4*Real.exp (1/4*lengthSq x) :=
    by linarith [Real.add_one_le_exp (1/4*lengthSq x)]
  simp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg hx (norm_nonneg _))]
  refine (mul_le_mul hb h (norm_nonneg _) (by positivity)).trans_eq ?_
  change 4 * _ * (K * _) = _
  rw [mul_mul_mul_comm,← Real.exp_add]
  congr 2
  ring

theorem coordinate_moment (L : Mat d) (z w : Params d) (i j : JIx d) :
    Integrable (fun x => (x i:ℂ) * (x j:ℂ) * (phaseFactor L x * wave z w x)) := by
  apply (wave_moment z w).mono'
    (((continuous_ofReal.comp (continuous_apply i)).mul
      (continuous_ofReal.comp (continuous_apply j))).aestronglyMeasurable.mul
        (element_integrable L z w).aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [norm_mul,norm_mul,norm_mul,phaseFactor_norm,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  nlinarith [length_coord x i,length_coord x j,sq_abs (x i),sq_abs (x j),sq_nonneg (|x i|-|x j|)]

theorem qdot_moment (L : Mat d) (z w : Params d) (A : Mat d) :
    Integrable (fun x => (qdot A x x:ℂ) * (phaseFactor L x * wave z w x)) := by
  simp only [qdot,Matrix.mulVec,dotProduct,ofReal_sum,ofReal_mul,Finset.mul_sum,Finset.sum_mul]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact ((coordinate_moment L z w i j).const_mul (A i j:ℂ)).congr
    (Eventually.of_forall fun x => by simp only; ring)

#print axioms qdot_moment
end Flandrin.Graph
