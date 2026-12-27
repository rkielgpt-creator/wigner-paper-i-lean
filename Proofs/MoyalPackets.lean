module
public import SupplementGraphDual

@[expose] public section

/-! Resolution of the identity on the dense generating family.
The two real Gaussian integrals are evaluated separately for
each phase coordinate. -/
noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate
variable {d : ℕ}

def moyalFactor (d : ℕ) := (Real.sqrt Real.pi)^d * (Real.pi/2)^d
theorem moyalFactor_pos (d : ℕ) : 0 < moyalFactor d := by
  unfold moyalFactor
  positivity

def coeffTransform (F : PhysicalH d) (s : Phase d) := ⟪coherent s,F⟫

def gaussCoef (b : ℂ) (t : ℝ) : ℂ :=
  exp ((-2:ℂ) * (t:ℂ)^2 + b*t + 0)

def gaussFreq (z w : Params d) : JIx d → ℂ :=
  Sum.elim (fun i => 2 * (z i + conj (w i))) (fun i => 2 * I * (conj (w i) - z i))

theorem gaussCoef_integral (b : ℂ) :
    (∫ t, gaussCoef b t) = (Real.sqrt (Real.pi/2):ℂ) * exp (b^2 / 8) := by
  unfold gaussCoef
  rw [integral_cexp_quadratic (by norm_num : (-2:ℂ).re < 0),neg_neg,
    ← real_half_power (show 0 ≤ Real.pi/2 by positivity)]
  push_cast
  congr 2
  ring

theorem gaussCoef_pair (z w : ℂ) :
    (∫ t, gaussCoef (2*(z + conj w)) t) *
      (∫ t, gaussCoef (2*I*(conj w - z)) t) =
      ((Real.pi:ℂ)/2) * exp (2*z*conj w) := by
  rw [gaussCoef_integral,gaussCoef_integral,mul_mul_mul_comm,←exp_add,←sq,
    ←ofReal_pow,Real.sq_sqrt (by positivity)]
  push_cast
  congr 2
  ring_nf
  simp only [I_sq]
  ring

theorem coeffTransform_packet (s : Phase d) (z : Params d) :
    coeffTransform (packetLp z) s = (Real.sqrt Real.pi:ℂ)^d *
      exp (-(lengthSq s : ℂ) + ∑ i, 2*z i*conj (param s i)) := by
  rw [coeffTransform,coherent_packet,inner_smul_left,packetLp_gram,←exp_sum,exp_add,
    ←exp_conj,map_neg,conj_ofReal]
  ring

theorem coeffTransform_pair (z w : Params d) (s : Phase d) :
    coeffTransform (packetLp z) s * conj (coeffTransform (packetLp w) s) =
      ((Real.sqrt Real.pi:ℂ)^d * (Real.sqrt Real.pi:ℂ)^d) *
        ∏ i, gaussCoef (gaussFreq z w i) (s i) := by
  rw [coeffTransform_packet,coeffTransform_packet,map_mul,map_pow,conj_ofReal,
    ←exp_conj,mul_mul_mul_comm,←exp_add]
  unfold gaussCoef
  rw [←exp_sum]
  congr 2
  simp only [length_sum,ofReal_sum,←Finset.sum_neg_distrib,map_add,map_sum,map_neg,
    map_mul,map_ofNat,conj_ofReal,starRingEnd_self_apply,Fintype.sum_sum_type,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [param,classicalParam,Function.comp_apply,map_add,map_mul,
    conj_ofReal,conj_I,gaussFreq,Sum.elim_inl,Sum.elim_inr]
  push_cast
  ring

theorem gaussCoef_integrable (b : ℂ) : Integrable (gaussCoef b) :=
  integrable_cexp_quadratic' (b := (-2:ℂ)) (by norm_num) b 0

theorem coeffTransform_pair_integrable (z w : Params d) :
    Integrable (fun s => coeffTransform (packetLp z) s *
      conj (coeffTransform (packetLp w) s)) := by
  simp_rw [coeffTransform_pair]
  exact (Integrable.fintype_prod (μ := fun _ : JIx d => (volume : Measure ℝ))
    (f := fun i => gaussCoef (gaussFreq z w i)) (fun _ => gaussCoef_integrable _)).const_mul _

theorem coeffTransform_pair_integral (z w : Params d) :
    (∫ s, coeffTransform (packetLp z) s * conj (coeffTransform (packetLp w) s)) =
      (moyalFactor d:ℂ) * ⟪packetLp w,packetLp z⟫ := by
  simp_rw [coeffTransform_pair]
  rw [integral_const_mul]
  change _ * (∫ s : Phase d, _ ∂Measure.pi (fun _ : JIx d => (volume : Measure ℝ))) = _
  rw [integral_fintype_prod_eq_prod (μ := fun _ : JIx d => (volume : Measure ℝ))
    (fun i => gaussCoef (gaussFreq z w i)),Fintype.prod_sum_type,
    ← Finset.prod_mul_distrib,packetLp_gram]
  simp only [gaussFreq,Sum.elim_inl,Sum.elim_inr,gaussCoef_pair,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,moyalFactor]
  push_cast
  ring

#print axioms coeffTransform_pair_integrable
#print axioms coeffTransform_pair_integral
end Flandrin.Graph
