module
public import SupplementGraphAnalytic

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

theorem element_entire (L : Mat d) : EntireForm (element L) := by
  intro a b c e
  let u (t : ℂ) := a + t • b
  let v (t : ℂ) := c + conj t • e
  let H (t : ℂ) := ‖carrier d‖ * Real.exp
    (3 * (lengthSq (unparam (u t)) + lengthSq (unparam (v t))))
  apply gauss_entire (F := fun x t => phaseFactor L x * wave (u t) (v t) x) (H := H)
  · unfold Function.uncurry wave packetExp u v
    have hf := phaseFactor_cont L
    fun_prop
  · intro x
    simp only [wave,packetExp,u,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      map_add,map_mul,starRingEnd_self_apply]
    fun_prop
  · intro t
    exact element_integrable _ _ _
  · unfold H
    simp only [length_sum,unparam,Sum.elim_inl,Sum.elim_inr,u,v]
    fun_prop
  · intro x t
    rw [norm_mul,phaseFactor_norm,one_mul]
    have hh := wave_bound (unparam (u t)) (unparam (v t)) x
    rw [param_unparam,param_unparam] at hh
    exact hh

theorem shift_identity {s t : Phase d} {L : Mat d}
    (h : t-s = paperJ d *ᵥ L *ᵥ (s+t)) (x : Phase d) :
    omega x (s-t) = qdot L x (s+t) := by
  rw [omega,←neg_sub t,h,Matrix.mulVec_neg,Matrix.mulVec_mulVec,paperJ_eq,
    Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.J_squared,Matrix.neg_mulVec,
    Matrix.one_mulVec,neg_neg]
  rfl

theorem shift_diagonal {s t : Phase d} {L : Mat d}
    (h : t-s = paperJ d *ᵥ L *ᵥ (s+t)) :
    -2*omega s t = qdot L (s+t) (s+t) := by
  rw [←shift_identity h]
  have he : omega (s+t) (s-t) = omega s s - omega s t + (omega t s - omega t t) := by
    simp only [omega,Matrix.mulVec_sub,add_dotProduct,dotProduct_sub]
    ring
  rw [he,omega_self,omega_self,omega_skew t s]
  ring

theorem shifted_wave {s t : Phase d} {L : Mat d} (hl : L.IsSymm)
    (h : t-s = paperJ d *ᵥ L *ᵥ (s+t)) (x : Phase d) :
    phaseFactor L x * coherentElement (fun z w => wave z w x) s t =
      phaseFactor L (x-(s+t)) * wave 0 0 (x-(s+t)) := by
  have hz (u : Phase d) : packetExp 0 0 u = -(lengthSq u:ℂ) := by
    rw [length_sum,ofReal_sum,←Finset.sum_neg_distrib,packetExp]
    apply Finset.sum_congr rfl
    intro i _
    simp
    ring
  have he : qdot L (x-(s+t)) (x-(s+t)) =
      qdot L x x - 2*qdot L x (s+t) + qdot L (s+t) (s+t) := by
    have ht := qdot_swap L hl.eq x (s+t)
    simp only [qdot,Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub] at ht ⊢
    linarith
  rw [coherent_wave,wave,hz,phaseFactor,phaseFactor,mul_left_comm _ (carrier d),
    mul_left_comm _ (carrier d),←Complex.exp_add,←Complex.exp_add]
  rw [he,←shift_diagonal h,shift_identity h]
  push_cast
  congr 2
  ring

theorem element_graph {s t : Phase d} {L : Mat d} (hl : L.IsSymm)
    (h : t-s = paperJ d *ᵥ L *ᵥ (s+t)) :
    coherentElement (element L) s t = element L 0 0 := by
  rw [coherent_integral]
  simp_rw [shifted_wave hl h]
  exact integral_sub_right_eq_self (fun x => phaseFactor L x * wave 0 0 x) (s+t)

#print axioms element_entire
#print axioms element_graph
end Flandrin.Graph
