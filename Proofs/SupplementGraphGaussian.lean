module
public import SupplementGraphCayley

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open WignerPaperIFixedPacket Function
open scoped SchwartzMap FourierTransform Matrix

def reorder (d : ℕ) : Phase d ≃L[ℝ] (Fin (Fintype.card (JIx d)) → ℝ) :=
  ({ toFun := fun x i => x ((Fintype.equivFin (JIx d)).symm i)
     invFun := fun x i => x (Fintype.equivFin (JIx d) i)
     left_inv := by intro x; ext i; simp
     right_inv := by intro x; ext i; simp
     map_add' := by intros; rfl
     map_smul' := by intros; rfl } : Phase d ≃ₗ[ℝ] (Fin (Fintype.card (JIx d)) → ℝ)).toContinuousLinearEquiv

def pure (d : ℕ) : 𝓢(Phase d,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reorder d)
    (tensorPi _ (fun _ => packetSchwartz 1 (by norm_num) 0 0))

theorem pure_apply (x : Phase d) : pure d x = Complex.exp (-(lengthSq x:ℂ)) := by
  rw [pure,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply,tensorPi_apply,
    lengthSq,dotProduct,ofReal_sum,←Finset.sum_neg_distrib,Complex.exp_sum,
    ←(Fintype.equivFin (JIx d)).prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  have he : reorder d x (Fintype.equivFin (JIx d) i) = x i := by
    change x ((Fintype.equivFin (JIx d)).symm _) = _
    rw [Equiv.symm_apply_apply]
  rw [he]
  change packetGaussian _ _ _ _ = _
  simp [packetGaussian,sq]

theorem qdot_temperate (L : Mat d) :
    (fun x => qdot L x x).HasTemperateGrowth := by
  have hx (i : JIx d) : (fun x : Phase d => x i).HasTemperateGrowth :=
    (ContinuousLinearMap.proj i : Phase d →L[ℝ] ℝ).hasTemperateGrowth
  have hy (i : JIx d) : (fun x : Phase d => ∑ j, L i j * x j).HasTemperateGrowth := by
    simpa only [Finset.sum_apply] using
      (HasTemperateGrowth.sum (s := Finset.univ) (f := fun j (x : Phase d) => L i j*x j)
        (fun j _ => (HasTemperateGrowth.const _).mul (hx j)))
  simpa only [qdot,Matrix.mulVec,dotProduct,Finset.sum_apply] using
    (HasTemperateGrowth.sum (s := Finset.univ)
      (f := fun i (x : Phase d) => x i*(∑ j, L i j*x j)) (fun i _ => (hx i).mul (hy i)))

theorem phase_temperate (L : Mat d) : (phaseFactor L).HasTemperateGrowth := by
  have he : phaseFactor L = (fun x => Complex.exp ((-(qdot L x x):ℝ)*I)) := by
    funext x
    rw [phaseFactor,ofReal_neg,mul_comm]
    ring_nf
  rw [he]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (qdot_temperate L).neg

abbrev Eucl (d : ℕ) := EuclideanSpace ℝ (JIx d)
def gaussian (L : Mat d) : 𝓢(Eucl d,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ))
    (SchwartzMap.smulLeftCLM ℂ (phaseFactor L) (carrier d • pure d))

theorem gaussian_apply (L : Mat d) (x : Phase d) :
    gaussian L (WithLp.toLp 2 x) =
      phaseFactor L x * (carrier d * Complex.exp (-(lengthSq x:ℂ))) := by
  rw [gaussian,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply (phase_temperate L)]
  change phaseFactor L x * (carrier d * pure d x) = _
  rw [pure_apply]

#print axioms gaussian_apply
end Flandrin.Graph
