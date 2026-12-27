module
public import QMetric

@[expose] public section
namespace Flandrin
open Matrix
open scoped Matrix
noncomputable section
/-- Williamson input in ordinary real matrix coordinates, separated from
the temporary inner product induced by the positive matrix Q. -/
structure MetricFrame {d:ℕ} (Q:Matrix (JIx d) (JIx d) ℝ) where
  q : Fin d→JIx d→ℝ
  p : Fin d→JIx d→ℝ
  r : Fin d→ℝ
  pos : ∀i,0<r i
  qq : ∀i j,qdot Q (q i) (q j)=if i=j then 1 else 0
  pp : ∀i j,qdot Q (p i) (p j)=if i=j then 1 else 0
  qp : ∀i j,qdot Q (q i) (p j)=0
  Aq : ∀i,metricHam Q *ᵥ q i=r i•p i
  Ap : ∀i,metricHam Q *ᵥ p i=(-r i)•q i

variable {d:ℕ} {Q:Matrix (JIx d) (JIx d) ℝ}
theorem qdot_smulL {n:Type*} [Fintype n] (M:Matrix n n ℝ) (a:ℝ) (x y:n→ℝ) :
    qdot M (a•x) y=a*qdot M x y := smul_dotProduct _ _ _
theorem qdot_smulR {n:Type*} [Fintype n] (M:Matrix n n ℝ) (a:ℝ) (x y:n→ℝ) :
    qdot M x (a•y)=a*qdot M x y := by simp only [qdot,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]
theorem MetricFrame.pq (f:MetricFrame Q) (h:Q.PosDef) (i j:Fin d) : qdot Q (f.p i) (f.q j)=0 := by
  rw [qdot_swap Q (by simpa using h.isHermitian.eq)]; exact f.qp j i
theorem MetricFrame.jqq (f:MetricFrame Q) (h:Q.PosDef) (i j:Fin d) : qdot (Matrix.J (Fin d) ℝ) (f.q i) (f.q j)=0 := by
  rw [←qdot_ham Q h,f.Aq,qdot_smulR,f.qp,mul_zero]
theorem MetricFrame.jpp (f:MetricFrame Q) (h:Q.PosDef) (i j:Fin d) : qdot (Matrix.J (Fin d) ℝ) (f.p i) (f.p j)=0 := by
  rw [←qdot_ham Q h,f.Ap,qdot_smulR,f.pq h,mul_zero]
theorem MetricFrame.jqp (f:MetricFrame Q) (h:Q.PosDef) (i j:Fin d) :
    qdot (Matrix.J (Fin d) ℝ) (f.q i) (f.p j)=(-f.r j)*(if i=j then 1 else 0) := by
  rw [←qdot_ham Q h,f.Ap,qdot_smulR,f.qq]
theorem MetricFrame.jpq (f:MetricFrame Q) (h:Q.PosDef) (i j:Fin d) :
    qdot (Matrix.J (Fin d) ℝ) (f.p i) (f.q j)=f.r j*(if i=j then 1 else 0) := by
  rw [←qdot_ham Q h,f.Aq,qdot_smulR,f.pp]
#print axioms MetricFrame.jqp
end
end Flandrin
