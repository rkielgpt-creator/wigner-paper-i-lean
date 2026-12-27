module
public import MatrixEnergy
public import Oriented
public import CompleteSquare

@[expose] public section
namespace Flandrin
open MeasureTheory Matrix Set Filter
open scoped Matrix ComplexInnerProductSpace
noncomputable section
def centeredCut {d:ℕ} (Q:Matrix (JIx d) (JIx d) ℝ) (m:JIx d→ℝ) (R:ℝ) : Set (PhaseX d) :=
  {x | qdot Q (splitP d x-m) (splitP d x-m) ≤ R}
theorem centeredCut_eq {d:ℕ} (Q:Matrix (JIx d) (JIx d) ℝ) (m:JIx d→ℝ) (r:Fin d→ℝ) (S:Matrix (JIx d) (JIx d) ℝ)
    (hs:S∈symplecticGroup (Fin d) ℝ) (he:Q=Sᵀ*frameDiag r*S) (R:ℝ) :
    centeredCut Q m R=(affSymp ((splitP d).symm (-(S *ᵥ m))) S hs) ⁻¹' phaseCut (fun i=>(r i)⁻¹) R := by
  ext x
  change (qdot Q (splitP d x-m) (splitP d x-m) ≤ R) ↔ quadraticWindow _ _≤R
  rw [he,qdot_pullback,diag_energy,Matrix.mulVec_sub]
  unfold quadraticWindow
  apply iff_of_eq; apply congrArg (fun v:ℝ=>v≤R)
  apply Finset.sum_congr rfl; intro i _
  congr 1
  change ((S *ᵥ splitP d x) (Sum.inl i)-(S *ᵥ m) (Sum.inl i))^2+((S *ᵥ splitP d x) (Sum.inr i)-(S *ᵥ m) (Sum.inr i))^2 =
    (-(S *ᵥ m) (Sum.inl i)+(S *ᵥ splitP d x) (Sum.inl i))^2+(-(S *ᵥ m) (Sum.inr i)+(S *ᵥ splitP d x) (Sum.inr i))^2
  ring
def affineEnergy {d:ℕ} (Q:Matrix (JIx d) (JIx d) ℝ) (l:JIx d→ℝ) (k:ℝ) (x:PhaseX d) :=
  qdot Q (splitP d x) (splitP d x) + (splitP d x ⬝ᵥ l) + k
def euclidEnergy {d:ℕ} (x:PhaseX d) := qdot (1:Matrix (JIx d) (JIx d) ℝ) (splitP d x) (splitP d x)
theorem affineEnergy_meas {d:ℕ} (Q:Matrix (JIx d) (JIx d) ℝ) (l:JIx d→ℝ) (k:ℝ) : Measurable (affineEnergy Q l k) := by
  have hc (i:JIx d) : Measurable (fun x:PhaseX d=>splitP d x i) :=
    (measurable_pi_apply i).comp (splitP d).toContinuousLinearEquiv.continuous.measurable
  change Measurable (fun x:PhaseX d=>(∑i:JIx d,splitP d x i*(∑j:JIx d,Q i j*splitP d x j))+(∑i:JIx d,splitP d x i*l i)+k)
  exact ((Finset.measurable_sum _ (fun i _=>(hc i).mul (Finset.measurable_sum _ (fun j _=>measurable_const.mul (hc j))))).add
    (Finset.measurable_sum _ fun i _=>(hc i).mul measurable_const)).add measurable_const
theorem euclidEnergy_meas {d:ℕ} : Measurable (@euclidEnergy d) := by
  convert affineEnergy_meas (1:Matrix (JIx d) (JIx d) ℝ) 0 0 using 1
  ext x; simp [euclidEnergy,affineEnergy]
theorem radius_nonpos_null {d:ℕ} (Q:Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (h:Q.PosDef) (m:JIx (d+1)→ℝ) (R:ℝ) (hR:R≤0) :
    phaseVolume (d+1) (centeredCut Q m R)=0 := by
  letI : NullSingletonClass (volume:Measure (ℝ×ℝ)) := show NullSingletonClass ((volume:Measure ℝ).prod (volume:Measure ℝ)) from inferInstance
  letI : NullSingletonClass (volume:Measure (PhaseX (d+1))) := show NullSingletonClass (Measure.pi (fun _:Fin (d+1)=>(volume:Measure (ℝ×ℝ)))) from inferInstance
  change volume (centeredCut Q m R)=0
  apply measure_mono_null _ (measure_singleton ((splitP (d+1)).symm m))
  intro x hx
  change qdot Q (splitP _ x-m) (splitP _ x-m)≤R at hx
  change x=(splitP _).symm m
  apply (splitP _).injective; rw [LinearEquiv.apply_symm_apply]
  by_contra hn
  have hp : 0<qdot Q (splitP _ x-m) (splitP _ x-m) := by
    simpa [qdot] using h.dotProduct_mulVec_pos (sub_ne_zero.mpr hn)
  linarith

#print axioms centeredCut_eq
#print axioms radius_nonpos_null
end
end Flandrin
