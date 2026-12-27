module
public import TorusShellEnergy

@[expose] public section
namespace Flandrin
open MeasureTheory Finset Real Complex
open scoped ComplexConjugate
noncomputable section
theorem weight_add {d:ℕ} (α β:Fin d→ℕ) (θ:Fin d→TorusOne):
 phaseWeight (α+β) θ=phaseWeight α θ*phaseWeight β θ := by
  simp only [phaseWeight,Pi.add_apply,Nat.cast_add,phaseMon,AddCircle.fourier_add,Finset.prod_mul_distrib]
theorem weight_zero {d:ℕ} (θ:Fin d→TorusOne):phaseWeight (0:Fin d→ℕ) θ=1 := by
  simp [phaseWeight,phaseMon,AddCircle.fourier_zero]
theorem torus_square_zero {d k:ℕ} (hk:0<k) (v:(Fin d→ℕ)→ℂ):
 ∫θ, (torusPolynomial (degreeShell d k) v θ)^2 ∂torusProb d=0 := by
  classical
  let s:=degreeShell d k
  let T (a b:Fin d→ℕ) (θ:Fin d→TorusOne):=(v a*v b)*phaseWeight (a+b) θ
  have hi(a b:Fin d→ℕ):Integrable (T a b) (torusProb d):=
    (continuous_const.mul (phaseWeight_cont _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (θ:Fin d→TorusOne): (torusPolynomial s v θ)^2=∑a∈s,∑b∈s,T a b θ := by
    unfold torusPolynomial;rw [pow_two,Finset.sum_mul];apply Finset.sum_congr rfl;intro a _
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro b _
    unfold T;rw [weight_add];ring
  change (∫θ, (torusPolynomial s v θ)^2 ∂torusProb d)=0
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _=>integrable_finsetSum _ fun b _=>hi a b)]
  apply Finset.sum_eq_zero;intro a ha
  rw [integral_finsetSum _ (fun b _=>hi a b)]
  apply Finset.sum_eq_zero;intro b hb
  have hs:∑i,a i=k := (Finset.mem_piAntidiag.mp ha).1
  have hn:(0:Fin d→ℕ)≠a+b := by
    intro h
    have h0(i:Fin d): a i=0 := by have H:=congrFun h i;change 0=a i+b i at H;omega
    simp [h0] at hs;omega
  have hz:=torus_orthogonal (a+b) (0:Fin d→ℕ)
  simp only [weight_zero,map_one,mul_one,ite_eq_right hn] at hz
  change (∫θ,(v a*v b)*phaseWeight (a+b) θ ∂torusProb d)=0
  rw [integral_const_mul,hz,mul_zero]
theorem torus_real_square {d k:ℕ} (hk:0<k) (v:(Fin d→ℕ)→ℂ):
 ∫θ,(torusPolynomial (degreeShell d k) v θ).re^2 ∂torusProb d =
 (∑α∈degreeShell d k,‖v α‖^2)/2 := by
  let P:=torusPolynomial (degreeShell d k) v
  have hP:Continuous P:=continuous_finsetSum _ (fun i _=>continuous_const.mul (phaseWeight_cont i))
  have hi:Integrable (fun θ=>P θ*conj (P θ)) (torusProb d):=
    (hP.mul (Complex.continuous_conj.comp hP)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj:Integrable (fun θ=>P θ^2) (torusProb d):=
    (hP.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have idθ(θ): (P θ).re^2=((P θ*conj (P θ)).re+(P θ^2).re)/2 :=by
    simp [Complex.mul_re,Complex.conj_re,Complex.conj_im,pow_two]
  change (∫θ,(P θ).re^2 ∂torusProb d)=_
  simp_rw [idθ]
  rw [integral_div]
  have hi':Integrable (fun θ=>(P θ*conj (P θ)).re) (torusProb d):=hi.re
  have hj':Integrable (fun θ=>(P θ^2).re) (torusProb d):=hj.re
  have hir:(∫θ,(P θ*conj (P θ)).re ∂torusProb d)=(∫θ,P θ*conj (P θ) ∂torusProb d).re:=integral_re hi
  have hjr:(∫θ,(P θ^2).re ∂torusProb d)=(∫θ,P θ^2 ∂torusProb d).re:=integral_re hj
  rw [integral_add hi' hj',hir,hjr]
  have H:=torus_poly_energy (degreeShell d k) v
  have Z:=torus_square_zero hk v
  change (∫θ,P θ*conj (P θ) ∂torusProb d)=_ at H
  change (∫θ,P θ^2 ∂torusProb d)=0 at Z
  rw [H,Z]
  simp only [Complex.re_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re,Complex.zero_re,add_zero]
#print axioms torus_square_zero
#print axioms torus_real_square
end
end Flandrin