module
public import SupplementGraphTranslate

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

def quadPush (L R : Mat d) := (paperJ d - L) * R * (paperJ d - L)ᵀ

theorem quadPush_rank (L : Mat d) (s x : Phase d) :
    qdot (quadPush L (Matrix.vecMulVec s s)) x x = shiftFreq L s x ^ 2 := by
  rw [quadPush,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose,
    qdot,Matrix.vecMulVec_mulVec,dotProduct_smul,shiftFreq,sq]
  rw [dotProduct_comm ((paperJ d - L) *ᵥ s)]
  rfl

def omegaCoeff (L : Mat d) (s x : Phase d) : ℂ := 2*I*shiftFreq L s x

theorem coeff_sq (L : Mat d) (s x : Phase d) :
    omegaCoeff L s x * omegaCoeff L s x =
      -4 * (qdot (quadPush L (Matrix.vecMulVec s s)) x x : ℂ) := by
  rw [omegaCoeff,quadPush_rank,ofReal_pow]
  ring_nf
  rw [I_sq]
  ring

theorem osc_norm (L : Mat d) (s x : Phase d) (t : ℝ) : ‖osc L s x t‖ = 1 := by
  simp [osc,Complex.norm_exp]

def oscInt (L : Mat d) (s : Phase d) (F : Phase d → ℂ) (t : ℝ) :=
  ∫ x, osc L s x t * F x

theorem oscInt_deriv (L : Mat d) (s : Phase d) {F : Phase d → ℂ}
    (h : Integrable F) (hk : Integrable (fun x => omegaCoeff L s x * F x)) (t : ℝ) :
    HasDerivAt (oscInt L s F) (oscInt L s (fun x => omegaCoeff L s x * F x) t) t := by
  have hi (G : Phase d → ℂ) (hg : Integrable G) (u : ℝ) :
      Integrable (fun x => osc L s x u * G x) := by
    have hc : Continuous (fun x => osc L s x u) := by
      unfold osc shiftFreq dotProduct
      fun_prop
    exact hg.bdd_mul (c := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun x => (osc_norm L s x u).le)
  have hd (x : Phase d) (u : ℝ) : HasDerivAt (fun r => osc L s x r * F x)
      (osc L s x u * (omegaCoeff L s x * F x)) u := by
    have he := (((hasDerivAt_id' u).ofReal_comp.mul_const (omegaCoeff L s x)).cexp).mul_const (F x)
    simpa only [omegaCoeff,osc,ofReal_one,one_mul,mul_assoc] using he
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x => osc L s x u * F x)
    (F' := fun u x => osc L s x u * (omegaCoeff L s x * F x)) (univ_mem : Set.univ ∈ 𝓝 t)
    (Eventually.of_forall fun u => (hi F h u).aestronglyMeasurable)
    (hi F h t) (hi _ hk t).aestronglyMeasurable
    (Eventually.of_forall fun x u _ => by rw [norm_mul,osc_norm,one_mul])
    hk.norm (Eventually.of_forall fun x u _ => hd x u)).2

#print axioms oscInt_deriv
end Flandrin.Graph
