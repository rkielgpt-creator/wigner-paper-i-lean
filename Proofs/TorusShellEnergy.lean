module
public import ShellKernel
public import HermiteActual

@[expose] public section
namespace Flandrin
open MeasureTheory Finset Real Complex Filter
open scoped ComplexConjugate
noncomputable section
def torusPolynomial {d:ℕ} (s:Finset (Fin d→ℕ)) (v:(Fin d→ℕ)→ℂ) (θ:Fin d→TorusOne):ℂ :=
 ∑α∈s,v α*phaseWeight α θ
theorem torus_poly_energy {d:ℕ} (s:Finset (Fin d→ℕ)) (v:(Fin d→ℕ)→ℂ) :
 ∫θ,(torusPolynomial s v θ)*conj (torusPolynomial s v θ) ∂torusProb d =
 ∑α∈s,v α*conj (v α) := by
  classical
  let μ:=torusProb d
  letI:IsFiniteMeasure μ := by dsimp [μ,torusProb];infer_instance
  let T (α β:Fin d→ℕ) (θ:Fin d→TorusOne) :=
       (v α*conj (v β))*(phaseWeight α θ*conj (phaseWeight β θ))
  have hc (α β:Fin d→ℕ): Continuous (T α β) := by
    exact continuous_const.mul ((phaseWeight_cont _).mul (Complex.continuous_conj.comp (phaseWeight_cont _)))
  have hI (α β:Fin d→ℕ):Integrable (T α β) μ :=
    (hc α β).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (θ:Fin d→TorusOne):torusPolynomial s v θ*conj (torusPolynomial s v θ)=∑α∈s,∑β∈s,T α β θ := by
    unfold torusPolynomial;rw [map_sum,Finset.sum_mul];apply Finset.sum_congr rfl;intro α _
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro β _;rw [map_mul];unfold T;ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun α _=>integrable_finsetSum _ fun β _=>hI α β)]
  apply Finset.sum_congr rfl;intro α hα
  rw [integral_finsetSum _ (fun β _=>hI α β)]
  change ∑β∈s,(∫θ,(v α*conj (v β))*(phaseWeight α θ*conj (phaseWeight β θ)) ∂torusProb d)=_
  simp_rw [integral_const_mul,torus_orthogonal]
  simp [mul_ite,hα]
theorem monomial_twist {d:ℕ} (α:Fin d→ℕ) (z:Fin d→ℂ) (θ:Fin d→TorusOne):
 shellMon α (fun i=>z i*phaseMon 1 (θ i)) = shellMon α z*phaseWeight α θ := by
  unfold shellMon phaseWeight
  simp only [mul_pow,phaseMon_pow,Finset.prod_mul_distrib,mul_assoc]
theorem signed_torus_energy {d:ℕ} (k:ℕ) (ϵ:(Fin d→ℕ)→ℝ) (he:∀i,ϵ i=1 ∨ ϵ i= -1)
 (z:Fin d→ℂ) (hz:∑i,‖z i‖^2=1) :
 ∫θ,(∑α∈degreeShell d k,(ϵ α:ℂ)*shellMon α (fun i=>z i*phaseMon 1 (θ i)))*
   conj (∑α∈degreeShell d k,(ϵ α:ℂ)*shellMon α (fun i=>z i*phaseMon 1 (θ i))) ∂torusProb d = 1 := by
  let s:=degreeShell d k
  let v (α:Fin d→ℕ):ℂ:=(ϵ α:ℂ)*shellMon α z
  have hθ (θ:Fin d→TorusOne) : (∑α∈degreeShell d k,(ϵ α:ℂ)*shellMon α (fun i=>z i*phaseMon 1 (θ i)))=torusPolynomial s v θ := by
    simp only [torusPolynomial,v,s,monomial_twist,mul_assoc]
  simp_rw [hθ,torus_poly_energy]
  have ap (α:Fin d→ℕ): v α*conj (v α)=((‖shellMon α z‖^2:ℝ):ℂ) := by
    rcases he α with h|h <;> simp [v,h,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp_rw [ap]
  rw [←Complex.ofReal_sum,monomial_norm_sum,hz,one_pow,Complex.ofReal_one]
#print axioms signed_torus_energy
end
end Flandrin