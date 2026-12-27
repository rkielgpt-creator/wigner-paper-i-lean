module
public import FrameData

@[expose] public section
namespace Flandrin
open Matrix
open scoped Matrix
noncomputable section
variable {d:ℕ} {Q:Matrix (JIx d) (JIx d) ℝ}
def metricCol (f:MetricFrame Q) : JIx d→JIx d→ℝ :=
  Sum.elim (fun i=>(Real.sqrt (f.r i))⁻¹•f.q i) (fun i=>(Real.sqrt (f.r i))⁻¹•f.p i)
def frameMat (f:MetricFrame Q) : Matrix (JIx d) (JIx d) ℝ := fun i j=>metricCol f j i
def frameDiag (r:Fin d→ℝ) : Matrix (JIx d) (JIx d) ℝ := Matrix.diagonal (Sum.elim (fun i=>(r i)⁻¹) (fun i=>(r i)⁻¹))
theorem frame_entry (f:MetricFrame Q) (M:Matrix (JIx d) (JIx d) ℝ) (i j:JIx d) :
    ((frameMat f)ᵀ*M*frameMat f) i j=qdot M (metricCol f i) (metricCol f j) := by rw [Matrix.mul_assoc]; rfl
theorem sqrt_inv_pair (r:ℝ) (h:0<r) : (Real.sqrt r)⁻¹*((Real.sqrt r)⁻¹*1)=r⁻¹ := by
  rw [mul_one,←mul_inv,←sq,Real.sq_sqrt h.le]
theorem sqrt_inv_rotate (r:ℝ) (h:0<r) : (Real.sqrt r)⁻¹*((Real.sqrt r)⁻¹*r)=1 := by
  rw [←mul_assoc,←mul_inv,←sq,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']
theorem frame_diagonal (f:MetricFrame Q) (h:Q.PosDef) : (frameMat f)ᵀ*Q*frameMat f=frameDiag f.r := by
  ext i j; rw [frame_entry]
  rcases i with i|i <;> rcases j with j|j
  · change qdot Q (_•f.q i) (_•f.q j) = _
    rw [qdot_smulL,qdot_smulR,f.qq]; by_cases he:i=j
    · subst j; simpa [frameDiag] using sqrt_inv_pair (f.r i) (f.pos i)
    · simp [frameDiag,he,Matrix.diagonal_apply]
  · change qdot Q (_•f.q i) (_•f.p j) = _
    rw [qdot_smulL,qdot_smulR,f.qp]; simp [frameDiag,Matrix.diagonal_apply]
  · change qdot Q (_•f.p i) (_•f.q j) = _
    rw [qdot_smulL,qdot_smulR,f.pq h]; simp [frameDiag,Matrix.diagonal_apply]
  · change qdot Q (_•f.p i) (_•f.p j) = _
    rw [qdot_smulL,qdot_smulR,f.pp]; by_cases he:i=j
    · subst j; simpa [frameDiag] using sqrt_inv_pair (f.r i) (f.pos i)
    · simp [frameDiag,he,Matrix.diagonal_apply]
theorem frame_symplectic (f:MetricFrame Q) (h:Q.PosDef) : frameMat f∈Matrix.symplecticGroup (Fin d) ℝ := by
  apply SymplecticGroup.mem_iff'.mpr; ext i j; rw [frame_entry]
  rcases i with i|i <;> rcases j with j|j
  · change qdot _ (_•f.q i) (_•f.q j) = _
    rw [qdot_smulL,qdot_smulR,f.jqq h]; simp [Matrix.J]
  · change qdot _ (_•f.q i) (_•f.p j) = _
    rw [qdot_smulL,qdot_smulR,f.jqp h]; by_cases he:i=j
    · subst j; simp [Matrix.J,sqrt_inv_rotate _ (f.pos i)]
    · simp [Matrix.J,he,Matrix.one_apply]
  · change qdot _ (_•f.p i) (_•f.q j) = _
    rw [qdot_smulL,qdot_smulR,f.jpq h]; by_cases he:i=j
    · subst j; simp [Matrix.J,sqrt_inv_rotate _ (f.pos i)]
    · simp [Matrix.J,he,Matrix.one_apply]
  · change qdot _ (_•f.p i) (_•f.p j) = _
    rw [qdot_smulL,qdot_smulR,f.jpp h]; simp [Matrix.J]
#print axioms frame_symplectic
#print axioms frame_diagonal
end
end Flandrin
