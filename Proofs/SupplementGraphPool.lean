module
public import SupplementGraphMoments

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

theorem qdot_add (A B : Mat d) (x : Phase d) :
    qdot (A+B) x x = qdot A x x + qdot B x x := by
  rw [qdot,Matrix.add_mulVec,dotProduct_add]
  rfl

theorem qdot_scale (A : Mat d) (s : ℝ) (x : Phase d) :
    qdot (s • A) x x = s * qdot A x x := by
  rw [qdot,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  rfl

def pool (L : Mat d) (z w : Params d) : Mat d →ₗ[ℝ] ℂ where
  toFun A := ∫ x, (qdot A x x:ℂ) * (phaseFactor L x * wave z w x)
  map_add' := by
    intro A B
    simp only [qdot_add,ofReal_add,add_mul]
    exact integral_add (qdot_moment _ _ _ _) (qdot_moment _ _ _ _)
  map_smul' := by
    intro c A
    simp only [qdot_scale,ofReal_mul,mul_assoc,integral_const_mul,RingHom.id_apply,
      Complex.real_smul]

theorem phaseFactor_deriv (P Q : Mat d) (t y : ℝ) (x : Phase d) :
    HasDerivAt (fun u => phaseFactor (mix P Q u y) x)
      (-I * (qdot P x x:ℂ) * phaseFactor (mix P Q t y) x) t := by
  simp only [phaseFactor,mix,qdot_add,qdot_scale]
  have h := ((((hasDerivAt_id' t).mul_const (qdot P x x)).add_const (y*qdot Q x x)).ofReal_comp.const_mul (-I)).cexp
  convert h using 1
  rw [one_mul,mul_comm]

theorem element_deriv (P Q : Mat d) (z w : Params d) (t y : ℝ) :
    HasDerivAt (fun u => element (mix P Q u y) z w)
      (-I * pool (mix P Q t y) z w P) t := by
  let F (u : ℝ) (x : Phase d) := phaseFactor (mix P Q u y) x * wave z w x
  let D (u : ℝ) (x : Phase d) := -I * ((qdot P x x:ℂ) * F u x)
  have hd (x : Phase d) (u : ℝ) : HasDerivAt (fun s => F s x) (D u x) u := by
    simpa only [F,D,mul_assoc] using (phaseFactor_deriv P Q u y x).mul_const (wave z w x)
  have hi := (qdot_moment (mix P Q t y) z w P).const_mul (-I)
  have hb (x : Phase d) (u : ℝ) (_ : u ∈ Set.univ) : ‖D u x‖ ≤ ‖D t x‖ := by
    simp only [D,F,norm_mul,phaseFactor_norm,le_refl]
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (univ_mem : Set.univ ∈ 𝓝 t)
    (Eventually.of_forall fun u => (element_integrable _ _ _).aestronglyMeasurable)
    (element_integrable _ _ _) hi.aestronglyMeasurable (Eventually.of_forall hb)
    hi.norm (Eventually.of_forall fun x u _ => hd x u)).2
  unfold D F at h
  rw [integral_const_mul] at h
  exact h

#print axioms element_deriv
end Flandrin.Graph
