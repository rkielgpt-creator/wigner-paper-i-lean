module
public import Bargmann
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Finset Filter
open scoped ComplexInnerProductSpace ComplexConjugate BigOperators Topology
noncomputable section
abbrev TorusOne := AddCircle (1:ℝ)
def phaseMon (n:ℤ) (t:TorusOne) : ℂ := AddCircle.fourier n t
theorem phaseMon_cont (n:ℤ) : Continuous (phaseMon n) := (AddCircle.fourier n).continuous
theorem phaseMon_pow (n:ℕ) (t:TorusOne) : (phaseMon 1 t)^n = phaseMon (n:ℤ) t := by
  induction n with
  | zero => simp [phaseMon,AddCircle.fourier_zero]
  | succ n ih => rw [pow_succ,ih]; simpa [phaseMon] using (AddCircle.fourier_add (m:=(n:ℤ)) (n:=1) (x:=t)).symm
theorem phaseMon_orthogonal (m k:ℕ) :
    (∫ t:TorusOne,phaseMon (m:ℤ) t * conj (phaseMon (k:ℤ) t) ∂AddCircle.haarAddCircle) = if k=m then 1 else 0 := by
  have h:=(orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T:=(1:ℝ)))) (k:ℤ) (m:ℤ)
  rw [ContinuousMap.inner_toLp] at h
  simpa [phaseMon,AddCircle.fourierLp, and_comm] using h
def torusProb (d:ℕ) := Measure.pi (fun _:Fin d => (AddCircle.haarAddCircle : Measure TorusOne))
def phaseWeight {d:ℕ} (k:Fin d→ℕ) (t:Fin d→TorusOne) : ℂ := ∏ i,phaseMon (k i:ℤ) (t i)
theorem torus_orthogonal {d:ℕ} (m k:Fin d→ℕ) :
    (∫t,phaseWeight m t*conj (phaseWeight k t) ∂torusProb d) = if k=m then 1 else 0 := by
  classical
  simp only [phaseWeight,map_prod,←Finset.prod_mul_distrib,torusProb]
  rw [integral_fintype_prod_eq_prod (μ:=fun _:Fin d=>(AddCircle.haarAddCircle:Measure TorusOne))
    (fun (i:Fin d) (t:TorusOne)=>phaseMon (m i:ℤ) t*conj (phaseMon (k i:ℤ) t))]
  simp only [phaseMon_orthogonal]
  split_ifs with h
  · subst k; simp
  · obtain ⟨i,hi⟩:=Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
#print axioms torus_orthogonal
end
end Flandrin
