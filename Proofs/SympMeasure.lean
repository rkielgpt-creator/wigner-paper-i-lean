module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Spatial
public import PhaseMeas
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
namespace Flandrin
open MeasureTheory Matrix
open scoped Matrix
noncomputable section
def splitP (d:ℕ) : PhaseX d≃ₗ[ℝ]((Fin d⊕Fin d)→ℝ) where
  toFun x := Sum.elim (fun i=>(x i).1) (fun i=>(x i).2)
  invFun x i := (x (Sum.inl i),x (Sum.inr i))
  left_inv x := by ext i <;> rfl
  right_inv x := by ext i; cases i <;> rfl
  map_add' x y := by ext i; cases i <;> rfl
  map_smul' a x := by ext i; cases i <;> rfl
def sympP {d:ℕ} (S:Matrix (Fin d⊕Fin d) (Fin d⊕Fin d) ℝ) (h:S∈symplecticGroup (Fin d) ℝ) : PhaseX d≃ₗ[ℝ]PhaseX d :=
  letI : Invertible S := (S.isUnit_iff_isUnit_det.mpr ((SymplecticGroup.det_eq_one h) ▸ isUnit_one)).invertible
  ((splitP d).trans (S.toLinearEquiv' (inferInstance))).trans (splitP d).symm
theorem sympP_apply {d:ℕ} (S:Matrix (Fin d⊕Fin d) (Fin d⊕Fin d) ℝ) (h:S∈symplecticGroup (Fin d) ℝ) (x:PhaseX d) :
    sympP S h x=(splitP d).symm (S *ᵥ splitP d x) := rfl
theorem sympP_det {d:ℕ} (S:Matrix (Fin d⊕Fin d) (Fin d⊕Fin d) ℝ) (h:S∈symplecticGroup (Fin d) ℝ) :
    LinearMap.det (sympP S h).toLinearMap=1 := by
  change LinearMap.det (((splitP d).symm.toLinearMap) ∘ₗ S.mulVecLin ∘ₗ (splitP d).toLinearMap)=_
  calc
    _=LinearMap.det S.mulVecLin := by simpa only [LinearEquiv.symm_symm] using LinearMap.det_conj S.mulVecLin (splitP d).symm
    _=_ := (Matrix.det_mulVecLin S).trans (SymplecticGroup.det_eq_one h)
theorem sympP_preserving {d:ℕ} (S:Matrix (Fin d⊕Fin d) (Fin d⊕Fin d) ℝ) (h:S∈symplecticGroup (Fin d) ℝ) :
    MeasurePreserving (sympP S h) (phaseVolume d) (phaseVolume d) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  change MeasurePreserving (sympP S h) volume volume
  refine ⟨(sympP S h).toContinuousLinearEquiv.continuous.measurable,?_⟩
  change Measure.map (sympP S h).toLinearMap volume=volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [sympP_det]; exact one_ne_zero),sympP_det]
  simp
#print axioms sympP_preserving
end
end Flandrin
