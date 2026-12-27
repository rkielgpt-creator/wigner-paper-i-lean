module
public import SupplementGraphWaves

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

theorem coherent_exp (s t x : Phase d) :
    -(lengthSq s:ℂ) - (lengthSq t:ℂ) + packetExp (param s) (param t) x =
    -(lengthSq (x-(s+t)):ℂ) + 2*I*((omega x (s-t):ℂ) + (omega s t:ℂ)) := by
  simp only [length_sum,omega_sum,packetExp,ofReal_sum,← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [param,classicalParam,Function.comp_apply,Pi.sub_apply,Pi.add_apply,
    map_add,map_mul,conj_ofReal,conj_I]
  push_cast
  ring_nf
  simp only [I_sq]
  ring

theorem coherent_wave (s t x : Phase d) :
    coherentElement (fun z w => wave z w x) s t =
      carrier d * Complex.exp (-(lengthSq (x-(s+t)):ℂ) +
        2*I*((omega x (s-t):ℂ) + (omega s t:ℂ))) := by
  unfold coherentElement wave
  rw [←Complex.exp_add, mul_left_comm,←Complex.exp_add,←sub_eq_add_neg,coherent_exp]

theorem coherent_integral (L : Mat d) (s t : Phase d) :
    coherentElement (element L) s t = ∫ x, phaseFactor L x *
      coherentElement (fun z w => wave z w x) s t := by
  unfold coherentElement element
  rw [←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

theorem wave_bound (s t x : Phase d) :
    ‖wave (param s) (param t) x‖ ≤ ‖carrier d‖ *
      Real.exp (3*(lengthSq s + lengthSq t)) * Real.exp (-(1/2:ℝ)*lengthSq x) := by
  have ht := congrArg Complex.re (coherent_exp s t x)
  simp [mul_re] at ht
  rw [wave,norm_mul,Complex.norm_exp,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have h₁ : lengthSq (x-(s+t)) ≥ 1/2*lengthSq x - 2*(lengthSq s + lengthSq t) := by
    simp only [length_sum,←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [Pi.add_apply,Pi.sub_apply]
    have h (a b c : ℝ) : 1/2*a^2 - 2*(b^2+c^2) ≤ (a-(b+c))^2 := by
      nlinarith [sq_nonneg (a-2*(b+c)),sq_nonneg (b-c)]
    linarith only [h (x (.inl i)) (s (.inl i)) (t (.inl i)),
      h (x (.inr i)) (s (.inr i)) (t (.inr i))]
  linarith

#print axioms wave_bound
end Flandrin.Graph
